//! Measures how long it takes to parse and solve a set of problems, for comparing changes to the solver.
//!
//! Every run starts with a new environment, so no nodes or cached operations of an earlier run are reused.
//! Run all cases with `cargo bench`, or a selection with `cargo bench -- <name>...`.

use std::fmt::Write;
use std::hint::black_box;
use std::time::{Duration, Instant};

use itertools::Itertools;
use rsbdd::TruthTableEntry;
use rsbdd::parser::ParsedFormula;

const MIN_RUNS: usize = 3;
const MAX_RUNS: usize = 1000;
const TIME_PER_CASE: Duration = Duration::from_secs(1);

const FILES: &[&str] = &[
    "tests/perf/8_queens.txt",
    "tests/perf/sudoku.txt",
    "examples/einstein.txt",
    "examples/sudoku.txt",
    "examples/eurovision_2021.txt",
    "examples/eurovision_2021_all.txt",
    "examples/peterson.txt",
    "examples/tower_of_hanoi.txt",
    "examples/peano_puzzle.txt",
    "examples/cliques.txt",
];

struct Case {
    name: String,
    formula: String,
    /// Also apply `--retain-choices true` to the result
    retain_choices: bool,
}

fn vars(prefix: &str, n: usize) -> impl Iterator<Item = String> + '_ {
    (0..n).map(move |i| format!("{prefix}{i}"))
}

/// Definitions which each use the previous definition twice
fn definition_chain(levels: usize) -> String {
    let mut formula = String::from("let d0 := a0;\n");
    for i in 1..=levels {
        let p = i - 1;
        writeln!(
            formula,
            "let d{i} := ({{d{p}}} & a{i}) | (b{i} & {{d{p}}});"
        )
        .expect("could not write formula");
    }
    write!(formula, "{{d{levels}}}").expect("could not write formula");
    formula
}

/// Equality of two binary numbers, with all bits of the first number ordered before the second
fn equal_numbers(bits: usize) -> String {
    let ordering = vars("a", bits).chain(vars("b", bits)).join(" | ");
    let equal = (0..bits).map(|i| format!("(a{i} <=> b{i})")).join(" & ");
    format!("(true | {ordering}) & {equal}")
}

/// A chain of if-then-else operations with interleaved conditions
fn multiplexer(select_bits: usize) -> String {
    fn mux(bit: usize, input: usize) -> String {
        if bit == 0 {
            return format!("i{input}");
        }
        let b = bit - 1;
        let (high, low) = (mux(b, 2 * input + 1), mux(b, 2 * input));
        format!("(if s{b} then {high} else {low})")
    }
    // the inputs are ordered before the select bits, the worst case for a multiplexer
    let inputs = vars("i", 1 << select_bits).join(" | ");
    format!("(true | {inputs}) & {}", mux(select_bits, 0))
}

fn cases() -> Vec<Case> {
    let case = |name: &str, formula: String| Case {
        name: name.to_string(),
        formula,
        retain_choices: false,
    };

    let mut cases = FILES
        .iter()
        .map(|path| {
            let formula = std::fs::read_to_string(path).expect("could not read input file");
            case(path, formula)
        })
        .collect::<Vec<_>>();

    cases.push(case("definition_chain", definition_chain(16)));
    cases.push(case("parity", vars("x", 400).join(" ^ ")));
    cases.push(case(
        "count_constant",
        format!("[{}] = 60", vars("x", 120).join(", ")),
    ));
    cases.push(case(
        "count_compare",
        format!(
            "[{}] <= [{}]",
            vars("x", 40).join(", "),
            vars("y", 40).join(", ")
        ),
    ));
    cases.push(case("equal_numbers", equal_numbers(14)));
    cases.push(case("multiplexer", multiplexer(4)));
    cases.push(Case {
        name: "retain_choices".to_string(),
        // no choice is omitted, as every omitted choice is printed
        formula: format!("[{}] >= 11", vars("x", 22).join(", ")),
        retain_choices: true,
    });
    cases
}

fn median(times: &mut [Duration]) -> Duration {
    times.sort_unstable();
    times[times.len() / 2]
}

fn main() {
    // cargo passes flags such as --bench, the other arguments select cases
    let selected = std::env::args()
        .skip(1)
        .filter(|a| !a.starts_with('-'))
        .collect::<Vec<_>>();

    println!(
        "{:<34} {:>5} {:>12} {:>12} {:>12} {:>10}",
        "case", "runs", "parse", "solve", "solve min", "nodes"
    );

    for case in cases() {
        if !selected.is_empty() && !selected.iter().any(|s| case.name.contains(s)) {
            continue;
        }

        let (mut parse, mut solve) = (Vec::new(), Vec::new());
        let mut nodes = 0;
        let start = Instant::now();
        while solve.len() < MIN_RUNS || (start.elapsed() < TIME_PER_CASE && solve.len() < MAX_RUNS)
        {
            let tick = Instant::now();
            let parsed = ParsedFormula::new(&mut case.formula.as_bytes(), None)
                .expect("could not parse formula");
            parse.push(tick.elapsed());

            let tick = Instant::now();
            let mut result = parsed.eval();
            if case.retain_choices {
                result = parsed
                    .env
                    .retain_choice_bottom_up(result, TruthTableEntry::True);
            }
            black_box(result);
            solve.push(tick.elapsed());
            nodes = parsed.env.size();
        }

        let ms = |d: Duration| format!("{:.3} ms", d.as_secs_f64() * 1e3);
        let solve_median = median(&mut solve);
        println!(
            "{:<34} {:>5} {:>12} {:>12} {:>12} {:>10}",
            case.name,
            solve.len(),
            ms(median(&mut parse)),
            ms(solve_median),
            ms(solve[0]),
            nodes
        );
    }
}
