//! Input which used to overflow the stack, panic or run forever. The tests run on the small stacks of test threads.

use std::io::{self, Read};
use std::process::{Command, Stdio};
use std::rc::Rc;
use std::time::{Duration, Instant};

use itertools::Itertools;
use rsbdd::NamedSymbol;
use rsbdd::bdd::{BDD, BDDEnv};
use rsbdd::parser::ParsedFormula;
use rsbdd::prover::{Outcome, Prover};

/// Parse a formula for the prover, which does not apply the rewrite rules
fn prove(formula: &str, time_limit: Option<Duration>) -> io::Result<Outcome> {
    let env = Rc::new(BDDEnv::new());
    let parsed = ParsedFormula::parse(env, &mut formula.as_bytes(), None)?;
    Prover::prove_within(&parsed, false, time_limit)
}

fn evaluate(formula: &str) -> io::Result<BDD<NamedSymbol>> {
    let parsed = ParsedFormula::new(&mut formula.as_bytes(), None)?;
    parsed.check_references()?;
    parsed.try_eval()
}

fn error(formula: &str) -> String {
    evaluate(formula)
        .err()
        .map_or_else(|| "no error".to_string(), |e| e.to_string())
}

fn assert_error(formula: &str, expected: &str) {
    let error = error(formula);
    assert!(error.contains(expected), "`{error}` for `{formula:.80}`");
}

#[test]
fn test_cyclic_definitions() -> io::Result<()> {
    assert_error(
        "let f := f & a; f",
        "the definition of `f` refers to itself",
    );
    assert_error("let f := {g}; let g := f; a", "refers to itself");
    assert!(evaluate("let f := a; let g := f & f; g <=> a")?.is_true());
    Ok(())
}

#[test]
fn test_large_numbers() -> io::Result<()> {
    assert_error("[a] = 99999999999999999999", "is not a number up to");
    assert!(evaluate("[a] <= 18446744073709551615")?.is_true());
    assert!(evaluate("[a] > 9223372036854775807")?.is_false());
    Ok(())
}

#[test]
fn test_induction_without_equation() {
    assert_error("induct x # x", "must be an equation");
}

#[test]
fn test_long_lists() -> io::Result<()> {
    let list = |separator: &str| (0..100_000).map(|i| format!("a{}", i % 10)).join(separator);
    for separator in [";", " & "] {
        let bdd = evaluate(&list(separator))?;
        assert!(!bdd.is_true() && !bdd.is_false());
    }
    let same = |operator: &str| vec!["a"; 100_000].join(operator);
    assert!(evaluate(&same(" ^ "))?.is_false());
    assert!(evaluate(&same(" <=> "))?.is_true());
    // the type checker and the rewriter also visit every constraint
    let constraints = "(x | -y) & ".repeat(50_000);
    assert!(evaluate(&format!("let a: type; let c: a; {constraints} -x & y"))?.is_false());
    assert!(evaluate(&format!("(p(A) -> x) & {constraints} -p(A) & x"))?.is_false());
    Ok(())
}

#[test]
fn test_deep_nesting() -> io::Result<()> {
    let nested = |n: usize| format!("{}a{}", "(".repeat(n), ")".repeat(n));
    evaluate(&nested(5_000))?;
    assert_error(&nested(100_000), "nested too deeply");
    assert_error(&vec!["a"; 100_000].join(" => "), "nested too deeply");
    assert_error(&vec!["a"; 100_000].join(" nand "), "nested too deeply");

    // the depth of a formula includes its definitions
    let definitions = (1..20_000)
        .map(|i| format!("let f{i} := -f{};", i - 1))
        .join("");
    assert_error(
        &format!("let f0 := a;{definitions} f19999"),
        "nested too deeply",
    );
    Ok(())
}

#[test]
fn test_fixed_points_without_solution() -> io::Result<()> {
    assert_error("lfp X # -X", "not monotonic in `X`");
    assert_error("gfp X # -X", "not monotonic in `X`");
    assert_error("(sum x # p(x) -> -p(x)) & p(A)", "not monotonic");
    assert!(evaluate("(lfp X # X | a) <=> a")?.is_true());
    Ok(())
}

#[test]
fn test_endless_rules() {
    for formula in [
        "(sum x # f(x) -> g(f(x))) & f(a) = b",
        "(sum x # f(x) -> f(h(x, x))) & f(a) = b",
        "(sum x # p(x) -> p(h(x, x))) & p(a)",
        "(sum x, y # f(x, y) -> f(y, x)) & f(a, b) = b",
    ] {
        assert_error(formula, "do not seem to terminate");
    }
}

/// An open problem for the prover: groups of exponent 3 with an identity of commutators
const HARD: &str = "(forall x, y, z # m(m(x, y), z) = m(x, m(y, z))) & (forall x # m(e, x) = x)
    & (forall x # m(i(x), x) = e) & (forall x # m(x, m(x, x)) = e)
    & (forall x, y # h(x, y) = m(x, m(y, m(i(x), i(y))))) => (forall x, y # h(h(x, y), y) = e)";

#[test]
fn test_prover_time_limit() -> io::Result<()> {
    let start = Instant::now();
    let outcome = prove(HARD, Some(Duration::from_secs(1)))?;
    assert!(matches!(outcome, Outcome::Unknown));
    assert!(start.elapsed() < Duration::from_secs(20));

    let outcome = prove("a | -a", Some(Duration::MAX))?;
    assert!(matches!(outcome, Outcome::Proven(..)));
    Ok(())
}

#[test]
fn test_prover_memory_limit() -> io::Result<()> {
    let prove = |limit: usize| {
        let env = BDDEnv::new();
        env.set_memory_limit(limit);
        // the goal needs a proof of a few steps
        let formula = "(forall x # p(x) => p(f(x))) & p(a) => p(f(f(f(a))))";
        let parsed = ParsedFormula::parse(Rc::new(env), &mut formula.as_bytes(), None)?;
        Prover::prove(&parsed, false)
    };
    assert!(matches!(prove(1 << 30)?, Outcome::Proven(..)));
    assert!(!matches!(prove(1)?, Outcome::Proven(..)));
    Ok(())
}

#[test]
fn test_contradictory_rules() -> io::Result<()> {
    for formula in [
        "p(A) -> -p(A); p(A)",
        "p(A) -> -p(A); q(B)",
        // the names of the rules are not unique, as the goal equates them
        "p(A) -> -p(A); f(B) -> C; -(forall x # x = A) | p(A)",
    ] {
        let error = prove(formula, None).err().map(|e| e.to_string());
        assert!(
            error.is_some_and(|e| e.contains("contradict each other")),
            "{formula}"
        );
    }
    let outcome = prove("p(A) -> true; p(A)", None)?;
    assert!(matches!(outcome, Outcome::Proven(..)));
    Ok(())
}

#[test]
fn test_closed_pipe() -> io::Result<()> {
    // the output is larger than the buffer of a pipe, and the reader stops after the first byte
    let formula = (0..12).map(|i| format!("(a{i} | -a{i})")).join(" & ");
    let mut child = Command::new(env!("CARGO_BIN_EXE_rsbdd"))
        .args(["-t", "-e", &formula])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdout) = child.stdout.take() {
        stdout.read_exact(&mut [0])?;
    }
    let output = child.wait_with_output()?;
    assert_eq!(String::from_utf8_lossy(&output.stderr), "");
    assert_eq!(output.status.code(), Some(10));
    Ok(())
}

#[test]
fn test_ignored_options() -> io::Result<()> {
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
        let output = Command::new(env!("CARGO_BIN_EXE_rsbdd"))
            .args(["--prove", "-e", "a"])
            .args(options)
            .output()?;
        let error = String::from_utf8_lossy(&output.stderr).into_owned();
        assert_eq!(output.status.code(), Some(2), "{options:?}");
        assert!(error.contains("cannot be used with"), "{error}");
    }
    let output = Command::new(env!("CARGO_BIN_EXE_rsbdd"))
        .args(["--timeout", "1", "-e", "a"])
        .output()?;
    assert_eq!(output.status.code(), Some(2));
    Ok(())
}
