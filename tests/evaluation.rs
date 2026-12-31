use std::fmt::Write;

use rsbdd::NamedSymbol;
use rsbdd::bdd::BDD;
use rsbdd::parser::ParsedFormula;

fn eval(formula: &str) -> BDD<NamedSymbol> {
    ParsedFormula::new(&mut formula.as_bytes(), None)
        .expect("could not parse formula")
        .eval()
}

#[test]
fn test_nested_definitions_are_solved_once() {
    // every definition uses the previous one twice, so expanding them takes 2^100 steps
    let mut chain = String::from("let d0 := a; ");
    for i in 1..=100 {
        let p = i - 1;
        write!(chain, "let d{i} := ({{d{p}}} & b) | (c & {{d{p}}}); ")
            .expect("could not write formula");
    }

    for (formula, expected) in [
        ("{d100}", "a & (b | c)"),
        // the definitions do not depend on the fixed-point variable
        ("lfp X # X | {d100}", "a & (b | c)"),
        // quantifiers bind the variables of a definition
        ("{d100} | exists a # {d100}", "b | c"),
    ] {
        assert!(
            eval(&format!("{chain} ({formula}) <=> ({expected})")).is_true(),
            "{formula}"
        );
    }
}

#[test]
fn test_grouping_of_long_lists_keeps_the_result() {
    // groups below and above the size that is solved separately, on either side of the operator
    for op in ["&", "|", "^", "<=>"] {
        for n in [2, 7, 8, 9, 20] {
            let list = |range: std::ops::Range<usize>| {
                range
                    .map(|i| format!("x{}", i % 11))
                    .collect::<Vec<_>>()
                    .join(&format!(" {op} "))
            };
            let flat = list(0..3 * n);
            let (a, b, c) = (list(0..n), list(n..2 * n), list(2 * n..3 * n));
            for grouped in [
                format!("({a}) {op} (({b}) {op} ({c}))"),
                format!("(({a}) {op} ({b})) {op} ({c})"),
            ] {
                assert!(
                    eval(&format!("({flat}) <=> ({grouped})")).is_true(),
                    "{grouped}"
                );
            }
        }
    }
}
