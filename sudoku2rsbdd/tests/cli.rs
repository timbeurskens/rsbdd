use std::io::Write;
use std::process::{Command, Output, Stdio};

const PUZZLE: &str =
    "53..7....6..195....98....6.8...6...34..8.3..17...2...6.6....28....419..5....8..79";

fn generate(puzzle: &str, args: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_sudoku2rsbdd"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to run sudoku2rsbdd");
    child
        .stdin
        .take()
        .expect("stdin is piped")
        .write_all(puzzle.as_bytes())
        .expect("failed to write puzzle");
    child
        .wait_with_output()
        .expect("failed to run sudoku2rsbdd")
}

/// The generated formula, without the comment containing the puzzle
fn formula(puzzle: &str) -> String {
    let output = generate(puzzle, &[]);
    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("non UTF-8 output");
    stdout.lines().skip(1).collect::<Vec<_>>().join("\n")
}

#[test]
fn test_zero_is_blank() {
    assert_eq!(formula(PUZZLE), formula(&PUZZLE.replace('.', "0")));
}

#[test]
fn test_hint_exceeds_grid_size() {
    let output = generate("5...............", &["-r", "2"]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("hint 5"));
}
