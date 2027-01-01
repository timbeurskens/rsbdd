use std::process::Command;

fn run(args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_rsbdd"))
        .args(args)
        .output()
        .expect("failed to run rsbdd");

    format!(
        "$ rsbdd {}\nstatus: {}\n--- stdout\n{}--- stderr\n{}",
        args.join(" "),
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

fn snapshot_file(name: &str, path: &std::path::Path) {
    let path = path
        .strip_prefix(env!("CARGO_MANIFEST_DIR"))
        .expect("file outside of crate")
        .to_str()
        .expect("non UTF-8 path");
    let output = [
        run(&["-t", "-f", "true", path]),
        run(&["-v", path]),
        run(&["-m", "-t", "-f", "true", path]),
    ]
    .join("\n");

    insta::assert_snapshot!(name, output);
}

#[test]
fn test_examples() {
    insta::glob!("../examples", "*.txt", |p| {
        // The truth table is too large for a snapshot: see test_hardest_logic_puzzle
        if !p.ends_with("hardest_logic_puzzle.txt") {
            snapshot_file("examples", p);
        }
    });
}

#[test]
fn test_hardest_logic_puzzle() {
    insta::assert_snapshot!(run(&["-m", "-v", "examples/hardest_logic_puzzle.txt"]));
}

#[test]
fn test_first_order_examples() {
    insta::glob!("../examples/fol", "*.txt", |p| {
        let path = p
            .strip_prefix(env!("CARGO_MANIFEST_DIR"))
            .expect("file outside of crate")
            .to_str()
            .expect("non UTF-8 path");
        insta::assert_snapshot!(run(&["--prove", path]));
    });
}

#[test]
fn test_data() {
    insta::glob!("data", "*.txt", |p| snapshot_file("data", p));
}

fn run_formulas(formulas: &[&str]) -> String {
    formulas
        .iter()
        .map(|f| run(&["-t", &format!("--evaluate={f}")]))
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn test_parse_errors() {
    insta::assert_snapshot!(run_formulas(&[
        "",
        "a &",
        "&",
        "(a",
        "a)",
        "a b",
        "[a, b",
        "[a] = ",
        "exists # a",
        "if a then b",
        "~a",
        "a & @ b",
        "a & \"unterminated",
        "-(a b c",
        "-[a, b] c d",
        "a & {undefined}",
        "let f := {undefined}; a & f",
        "let f := a; let g := f; let f := b; g",
        "let g := f; let f := a; g",
        "forall x # (x | p(x))",
        "sum x # q(x) -> x; q(A)",
        "let d := x; forall x # d | p(x)",
    ]));
}

#[test]
fn test_formula_edge_cases() {
    insta::assert_snapshot!(run_formulas(&[
        "true & false",
        "-(-a)",
        "a & -a",
        "a ^ a",
        "a nand a",
        "a nor a",
        "a <= b",
        "a <=> b",
        "if a then b else c",
        "[a, b] = 3",
        "[a, b] >= 0",
        "[a, b] < 0",
        "[a, b] > 2",
        "[a, a] = 1",
        "[a] = [b]",
        "[a, b] < [c]",
        "[a] > []",
        "exists z # a",
        "exists a, a # a & b",
        "forall a # a",
        "forall a # a | -a",
        "nu X # X & a",
        "mu X # X | a",
        "mu X # X",
        "nu X # X",
        "\"only a comment\" a",
        "a and b or not c",
    ]));
}

/// A variable name can be bound as a term and as a boolean by different quantifiers
#[test]
fn test_shadowed_variables() {
    insta::assert_snapshot!(run_formulas(&[
        "forall x # (x | exists x # p(x))",
        "forall x # (p(x) | exists x # x & a)",
    ]));
}

#[test]
fn test_prove_mixed_variable() {
    insta::assert_snapshot!(run(&["--prove", "-e", "(forall x # x | p(x)) => p(A)"]));
}

#[test]
fn test_ordering_with_unused_variables() {
    let ordering = "tests/data/ordering/unused_variables.txt";

    insta::assert_snapshot!(
        ["a | (b & -b)", "a & -b"]
            .map(|f| run(&["-t", "-f", "true", "-o", ordering, "-e", f]))
            .join("\n")
    );
}

#[test]
fn test_benchmark_requires_a_run() {
    insta::assert_snapshot!(run(&["-b", "0", "-e", "true"]));
}

#[test]
fn test_default_output() {
    insta::assert_snapshot!(run(&["examples/4_queens.txt"]));
}

#[test]
fn test_witness() {
    insta::assert_snapshot!(run(&["--prove", "--witness", "examples/fol/sudoku.txt"]));
}

#[test]
fn test_witness_values() {
    insta::assert_snapshot!(run(&[
        "--prove",
        "--witness",
        "examples/fol/steamroller.txt"
    ]));
}

#[test]
fn test_rewritten() {
    insta::assert_snapshot!(run(&[
        "-w",
        "-",
        "tests/data/rewrite_open_atoms_is_true.txt"
    ]));
}

#[test]
fn test_type_errors() {
    insta::assert_snapshot!(run_formulas(&[
        "let a: type; let c: a; let f: (a) -> a; f(c, c) = c",
        "let a, b: type; let c: a; let p: (b) -> bool; p(c)",
        "let a: type; let c: a; c",
        "let a: type; let p: (a) -> bool; exists x: a # p(p(x))",
        "let a, b: type; let c: a; let d: b; c = d",
        "forall x: a # true",
        "let f: pi T # (T) -> T; let a: type; let c: a; f(c, c) = c",
        "let a: type; let a: type; true",
        "let type: type; true",
        "exists p(_): bool # p(a)",
    ]));
}

/// The type checker should not overflow the stack on a long list of constraints
#[test]
fn test_type_check_long_list() {
    let run = |last: &str| {
        let formula = format!(
            "let a: type; let c: a; {}{last}",
            "(x | -y) & ".repeat(10_000)
        );
        let output = Command::new(env!("CARGO_BIN_EXE_rsbdd"))
            .args(["-e", &formula])
            .output()
            .expect("failed to run rsbdd");
        (
            output.status.code(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };

    let (status, stderr) = run("x");
    assert_eq!(status, Some(10), "{stderr}");

    let (status, stderr) = run("c");
    assert_eq!(status, Some(1), "{stderr}");
    assert!(stderr.contains("type error: c is a term"), "{stderr}");
}

#[test]
fn test_declarations() {
    insta::assert_snapshot!(run_formulas(&[
        // a declaration does not make a definition, and `p` and `q` are still propositions
        "let p, q: bool; let d := p & q; d",
        "let a: type; let c, d: a; let f: (a) -> a; forall x: a # f(x) = f(x)",
        "let a: type; let c, d: a; exists x: a # x = c",
    ]));
}

/// Options without an effect on a proof are rejected, and a time limit requires a proof
#[test]
fn test_ignored_options() {
    for options in [
        &["-t"][..],
        &["-v"],
        &["-m"],
        &["-r"],
        &["-g"],
        &["-b", "2"],
        &["-c", "true"],
        &["-f", "true"],
        &["-d", "-"],
        &["-p", "-"],
        &["-w", "-"],
        &["-o", "ordering.txt"],
    ] {
        let output = run(&[&["--prove", "-e", "a"], options].concat());
        assert!(output.contains("status: 2\n"), "{output}");
        assert!(output.contains("cannot be used with"), "{output}");
    }
    let output = run(&["--timeout", "1", "-e", "a"]);
    assert!(output.contains("status: 2\n"), "{output}");
}
