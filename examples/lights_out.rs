//! Finds all solvable boards of the Lights Out puzzle, using a [`BDDSet`] as set of states.
//!
//! Pressing a light toggles it and its direct neighbours. The goal is to switch all lights off.
//! A board is a number in which bit `i` tells whether light `i` is on, so 5 by 5 lights have 2^25 boards.
//! The solvable boards are those that can be reached from the dark board, as every press undoes itself.
//!
//! Run with `cargo run --release --example lights_out`

use std::rc::Rc;

use rsbdd::bdd::{BDD, BDDEnv};
use rsbdd::set::BDDSet;

/// The lights toggled by pressing `light`
fn toggled(n: usize, light: usize) -> Vec<usize> {
    let (row, col) = (light / n, light % n);
    (0..n * n)
        .filter(|other| (other / n).abs_diff(row) + (other % n).abs_diff(col) <= 1)
        .collect()
}

/// The boards obtained by pressing `light` on every board in `boards`
fn press(env: &BDDEnv<usize>, n: usize, light: usize, boards: BDD<usize>) -> BDD<usize> {
    toggled(n, light).into_iter().fold(boards, |boards, i| {
        let on = env.exists_impl(&i, env.and(boards.clone(), env.var(i)));
        let off = env.exists_impl(&i, env.and(boards, env.not(env.var(i))));
        // exchange the boards in which light i is on and off
        env.ite(env.var(i), off, on)
    })
}

/// All boards that can be reached from the dark board
fn solvable(n: usize) -> BDDSet {
    let env = Rc::new(BDDEnv::new());
    let reached = BDDSet::from_element(0, n * n, &env);
    loop {
        let before = reached.clone();
        for light in 0..n * n {
            let next = press(&env, n, light, reached.bdd.borrow().clone());
            reached.union(&BDDSet::from_bdd(&next, n * n, &env));
        }
        if reached == before {
            return reached;
        }
    }
}

/// Reads a board from rows in which `#` is a light that is on
fn board(rows: &[&str]) -> usize {
    rows.concat()
        .chars()
        .enumerate()
        .filter(|&(_, c)| c == '#')
        .map(|(i, _)| 1 << i)
        .sum()
}

fn main() {
    let solvable = solvable(5);
    println!(
        "The solvable boards are stored in {} BDD nodes",
        solvable.bdd.borrow().node_list().len()
    );

    for rows in [
        ["#####", "#####", "#####", "#####", "#####"],
        ["#...#", ".#.#.", "..#..", ".#.#.", "#...#"],
        ["#....", ".....", ".....", ".....", "....."],
    ] {
        let verdict = if solvable.contains(board(&rows)) {
            "can be solved"
        } else {
            "cannot be solved"
        };
        println!("\n{}\n{verdict}", rows.join("\n"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Compares the set with a search which visits the boards one by one
    #[test]
    fn test_solvable_boards_match_explicit_search() {
        for n in 1..=4 {
            let mut reached = vec![false; 1 << (n * n)];
            let mut stack = vec![0];
            while let Some(board) = stack.pop() {
                if !std::mem::replace(&mut reached[board], true) {
                    stack.extend((0..n * n).map(|light| {
                        toggled(n, light)
                            .into_iter()
                            .fold(board, |b, i| b ^ (1 << i))
                    }));
                }
            }

            let solvable = solvable(n);
            for (board, &expected) in reached.iter().enumerate() {
                assert_eq!(solvable.contains(board), expected, "{n} by {n}: {board:b}");
            }
        }
    }
}
