use std::env;
use std::fs::File;

use pretty_assertions::{assert_eq, assert_ne};

use rsbdd::bdd::*;
use rsbdd::bdd_io::*;
use rsbdd::{TruthTableEntry, bdd};

type BDD = bdd::BDD<usize>;

#[test]
fn test_equivalence() {
    let e = BDDEnv::new();

    assert_ne!(e.var(0), e.var(1));
    assert_eq!(e.var(0), e.var(0));

    let _true = e.mk_const(true);
    let _false = e.mk_const(false);

    assert_eq!(e.mk_const(true), e.mk_const(true));
    assert_eq!(e.mk_const(false), e.mk_const(false));
    assert_ne!(e.mk_const(true), e.mk_const(false));
    assert_ne!(e.mk_const(false), e.mk_const(true));

    assert_eq!(e.and(_true.clone(), _true.clone()), _true);
    assert_ne!(e.and(e.var(0), e.var(1)), e.and(e.var(1), e.var(2)));
    assert_eq!(e.and(e.var(0), e.var(1)), e.and(e.var(1), e.var(0)));

    assert_eq!(e.not(e.var(0)), e.mk_choice(_false, 0, _true))
}

#[test]
fn test_simplifications() {
    let e = BDDEnv::new();

    let _v0 = e.var(0);

    // true, false, v0
    assert_eq!(e.size(), 3);

    let _v1 = e.var(1);

    // true, false, v0, v1
    assert_eq!(e.size(), 4);

    let _v0 = e.var(0);

    // true, false, v0
    assert_eq!(e.size(), 4);
}

#[test]
fn test_simple_duplicates() {
    let e = BDDEnv::new();

    assert_eq!(e.duplicates(e.var(0)), 0);

    assert_eq!(e.duplicates(e.mk_const(true)), 0);

    assert_eq!(e.duplicates(e.and(e.mk_const(true), e.mk_const(false))), 0);

    assert_eq!(e.duplicates(e.and(e.mk_const(false), e.var(0))), 0);

    assert_eq!(e.duplicates(e.and(e.mk_const(true), e.var(0))), 0);

    assert_eq!(
        e.duplicates(e.amn(
            &vec![1, 2].iter().map(|&i| e.var(i)).collect::<Vec<BDD>>(),
            1,
        )),
        0
    );
}

#[test]
fn trivial_bdd() {
    let e = BDDEnv::new();

    assert_eq!(e.and(e.mk_const(true), e.mk_const(true)), e.mk_const(true));
    assert_eq!(
        e.and(e.mk_const(false), e.mk_const(true)),
        e.mk_const(false)
    );
    assert_eq!(e.and(e.var(0), e.mk_const(false)), e.mk_const(false));
    assert_eq!(e.and(e.var(0), e.mk_const(true)), e.var(0));

    assert_eq!(e.or(e.mk_const(true), e.mk_const(false)), e.mk_const(true));
    assert_eq!(e.or(e.mk_const(true), e.var(0)), e.mk_const(true));
    assert_eq!(e.or(e.mk_const(false), e.var(0)), e.var(0));
}

#[test]
fn test_combined() {
    let e = BDDEnv::new();

    assert_eq!(
        e.and(
            e.or(e.var(0), e.not(e.var(0))),
            e.or(e.var(1), e.not(e.var(1))),
        ),
        e.mk_const(true)
    );
    assert_eq!(e.xor(e.mk_const(true), e.mk_const(true)), e.mk_const(false));
    assert_eq!(e.xor(e.mk_const(false), e.mk_const(true)), e.mk_const(true));
    assert_eq!(
        e.xor(e.mk_const(false), e.mk_const(false)),
        e.mk_const(false)
    );
    assert_eq!(e.eq(e.var(0), e.var(0)), e.mk_const(true));
}

#[test]
fn test_quantifiers() {
    let e = BDDEnv::new();

    assert_eq!(
        e.exists(vec![0], e.or(e.var(0), e.var(1))),
        e.mk_const(true)
    );
    assert_eq!(e.all(vec![0], e.var(0)), e.mk_const(false));
    assert_eq!(e.all(vec![0], e.mk_const(true)), e.mk_const(true));
    assert_eq!(e.exists(vec![0], e.mk_const(false)), e.mk_const(false));
}

#[test]
fn test_quantifier_lists() {
    let e = BDDEnv::new();

    assert_eq!(
        e.exists(vec![0, 1], e.var(2)),
        e.exists(vec![0], e.exists(vec![1], e.var(2)))
    );
    assert_eq!(
        e.exists(vec![0, 1], e.var(1)),
        e.exists(vec![0], e.exists(vec![1], e.var(1)))
    );
    assert_eq!(
        e.all(vec![0, 1], e.var(1)),
        e.all(vec![0], e.all(vec![1], e.var(1)))
    );
    assert_eq!(
        e.all(vec![0, 1], e.var(1)),
        e.all(vec![0], e.all(vec![1], e.var(1)))
    );
}

#[test]
fn test_fixedpoint() {
    let e = BDDEnv::new();

    assert_eq!(
        e.fp(e.mk_const(false), |x: BDD| e.or(x, e.mk_const(true))),
        e.mk_const(true)
    );
}

#[test]
fn test_implication_biimplication() {
    let e = BDDEnv::new();

    assert_eq!(
        e.implies(e.var(0), e.var(1)),
        e.or(e.not(e.var(0)), e.var(1))
    );

    assert_eq!(
        e.eq(e.var(0), e.var(1)),
        e.and(e.implies(e.var(0), e.var(1)), e.implies(e.var(1), e.var(0)))
    );

    assert_eq!(
        e.eq(e.var(0), e.var(1)),
        e.and(
            e.or(e.not(e.var(0)), e.var(1)),
            e.or(e.not(e.var(1)), e.var(0)),
        )
    );
}

#[test]
fn test_ite() {
    let e = BDDEnv::new();

    assert_eq!(e.ite(e.mk_const(true), e.var(0), e.var(1)), e.var(0));
    assert_eq!(e.ite(e.mk_const(false), e.var(0), e.var(1)), e.var(1));
    assert_eq!(
        e.ite(e.var(0), e.mk_const(false), e.mk_const(true)),
        e.not(e.var(0))
    );
}

#[test]
fn test_exn() {
    let e = BDDEnv::new();

    assert_eq!(e.exn(&[], 0), e.mk_const(true));
    assert_eq!(e.exn(&[], 1), e.mk_const(false));
    assert_eq!(
        e.exn(&vec![0].iter().map(|&i| e.var(i)).collect::<Vec<BDD>>(), 1,),
        e.var(0)
    );
    assert_eq!(
        e.exn(
            &vec![0, 1].iter().map(|&i| e.var(i)).collect::<Vec<BDD>>(),
            1,
        ),
        e.or(
            e.and(e.not(e.var(0)), e.var(1)),
            e.and(e.not(e.var(1)), e.var(0)),
        )
    );
}

#[test]
fn test_aln() {
    let e = BDDEnv::new();

    assert_eq!(e.aln(&[], 0), e.mk_const(true));
    assert_eq!(
        e.aln(&vec![0].iter().map(|&i| e.var(i)).collect::<Vec<BDD>>(), 0,),
        e.mk_const(true)
    );
    assert_eq!(
        e.aln(&vec![0].iter().map(|&i| e.var(i)).collect::<Vec<BDD>>(), 1,),
        e.var(0)
    );
    assert_eq!(
        e.aln(
            &vec![0, 1].iter().map(|&i| e.var(i)).collect::<Vec<BDD>>(),
            1,
        ),
        e.or(e.var(0), e.var(1))
    );
    assert_eq!(
        e.aln(
            &vec![0, 1, 2]
                .iter()
                .map(|&i| e.var(i))
                .collect::<Vec<BDD>>(),
            1,
        ),
        e.or(e.or(e.var(0), e.var(1)), e.var(2))
    );
}

#[test]
fn test_amn() {
    let e = BDDEnv::new();

    assert_eq!(e.amn(&[], 1), e.mk_const(true));
    assert_eq!(e.amn(&[], 0), e.mk_const(true));
    assert_eq!(
        e.amn(&vec![0].iter().map(|&i| e.var(i)).collect::<Vec<BDD>>(), 0,),
        e.not(e.var(0))
    );
    assert_eq!(
        e.amn(&vec![0].iter().map(|&i| e.var(i)).collect::<Vec<BDD>>(), 1,),
        e.mk_const(true)
    );
    assert_eq!(
        e.amn(
            &vec![0, 1].iter().map(|&i| e.var(i)).collect::<Vec<BDD>>(),
            1,
        ),
        e.or(
            e.and(e.not(e.var(0)), e.not(e.var(1))),
            e.or(
                e.and(e.var(0), e.not(e.var(1))),
                e.and(e.not(e.var(0)), e.var(1)),
            ),
        )
    );
    assert_ne!(
        e.amn(
            &vec![0, 1, 2]
                .iter()
                .map(|&i| e.var(i))
                .collect::<Vec<BDD>>(),
            1,
        ),
        e.mk_const(false)
    );
}

#[test]
fn test_amn_quantifiers() {
    // try remapping variables using existential quantifiers
    let e = BDDEnv::new();

    // // simple case: 1 != 2
    // assert_ne!(e.var(1), e.var(2));

    // // 1 == exists(2, 1 == 2 && 2)
    // assert_eq!(e.var(1), e.exists(2, e.and(e.eq(e.var(1), e.var(2)), e.var(2))));

    // amn([0, 1, 2], 2) != amn([3, 4, 5], 2)
    assert_ne!(
        e.amn(
            &vec![0, 1, 2]
                .iter()
                .map(|&i| e.var(i))
                .collect::<Vec<BDD>>(),
            2,
        ),
        e.amn(
            &vec![3, 4, 5]
                .iter()
                .map(|&i| e.var(i))
                .collect::<Vec<BDD>>(),
            2,
        )
    );

    // amn([0, 1, 2], 2) == exists([3, 4, 5], 0 == 3 && 1 == 4 && 2 == 5 && amn([3, 4, 5], 2))
    assert_eq!(
        e.amn(
            &vec![0, 1, 2]
                .iter()
                .map(|&i| e.var(i))
                .collect::<Vec<BDD>>(),
            2,
        ),
        e.exists(
            vec![3],
            e.exists(
                vec![4],
                e.exists(
                    vec![5],
                    e.and(
                        e.eq(e.var(0), e.var(3)),
                        e.and(
                            e.eq(e.var(1), e.var(4)),
                            e.and(
                                e.eq(e.var(2), e.var(5)),
                                e.amn(
                                    &vec![3, 4, 5]
                                        .iter()
                                        .map(|&i| e.var(i))
                                        .collect::<Vec<BDD>>(),
                                    2,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
    );
}

#[test]
fn test_model() {
    let e = BDDEnv::new();

    let bdd = e.and(e.var(0), e.var(1));
    let model = e.model(bdd);

    dbg!(&model);

    assert_eq!(e.implies(model.clone(), e.var(0)), e.mk_const(true));
    assert_eq!(e.implies(model.clone(), e.var(1)), e.mk_const(true));
    assert_ne!(e.implies(model, e.var(2)), e.mk_const(true));
}

#[test]
fn test_exn_model() {
    let e = BDDEnv::new();

    // semi-exhaustive test for exactly n
    for n in 0..15 {
        for c in 0..=n {
            let vars: Vec<BDD> = (0..n).map(|i| e.var(i)).collect();
            let expr = e.exn(&vars, c.try_into().unwrap());
            let model = e.model(expr);

            let mut count = 0;
            for i in vars {
                if e.implies(model.clone(), i) == e.mk_const(true) {
                    count += 1;
                }
            }

            assert_eq!(count, c);
        }
    }
}

#[test]
fn test_exn_interference_model() {
    let e = BDDEnv::new();

    // semi-exhaustive test for exactly n
    for n in 1..8 {
        for o in 0..n {
            for c in 0..=n {
                println!("n: {}, o: {}, c: {}", n, o, c);

                let vars: Vec<BDD> = (0..n).map(|i| e.var(i)).collect();
                let vars_interference: Vec<BDD> = (n - o..(2 * n)).map(|i| e.var(i)).collect();

                let expr = e.exn(&vars, c.try_into().unwrap());
                let expr_interference = e.exn(&vars_interference, c.try_into().unwrap());

                let expr_comb = e.and(expr, expr_interference);

                let model = e.model(expr_comb);

                let mut count = 0;
                for i in vars {
                    if e.implies(model.clone(), i) == e.mk_const(true) {
                        count += 1;
                    }
                }

                assert_eq!(count, c);

                count = 0;
                for i in vars_interference {
                    if e.implies(model.clone(), i) == e.mk_const(true) {
                        count += 1;
                    }
                }

                assert_eq!(count, c);
            }
        }
    }
}

#[test]
fn test_amn_model() {
    let e = BDDEnv::new();

    // non-exhaustive test for at most n
    for n in 0..15 {
        for c in 0..=n {
            let vars: Vec<BDD> = (0..n).map(|i| e.var(i)).collect();
            let expr = e.amn(&vars, c.try_into().unwrap());
            let model = e.model(expr);

            let mut count = 0;
            for i in vars {
                if e.implies(model.clone(), i) == e.mk_const(true) {
                    count += 1;
                }
            }
            assert!(count <= c);
        }
    }
}

#[test]
fn test_aln_model() {
    let e = BDDEnv::new();

    // non-exhaustive test for at least n
    for n in 0..15 {
        for c in 0..=n {
            let vars: Vec<BDD> = (0..n).map(|i| e.var(i)).collect();
            let expr = e.aln(&vars, c as i64);
            let model = e.model(expr);

            let mut count = 0;
            for i in vars {
                if e.implies(model.clone(), i) == e.mk_const(true) {
                    count += 1;
                }
            }
            assert!(count >= c);
        }
    }
}

#[test]
fn test_count_geq_leq_eq() {
    let e = BDDEnv::new();
    assert_eq!(e.count_eq(&[], &[]), e.mk_const(true));

    assert_eq!(e.count_eq(&[e.var(0)], &[e.var(0)]), e.mk_const(true));

    assert_eq!(e.count_eq(&[e.var(0)], &[]), e.not(e.var(0)));

    assert_eq!(
        e.count_eq(&[e.var(0)], &[e.var(1)]),
        e.eq(e.var(0), e.var(1))
    );

    assert_eq!(
        e.count_eq(&[e.var(0), e.var(1)], &[e.var(1), e.var(0)]),
        e.mk_const(true)
    );

    assert_eq!(e.count_leq(&[], &[]), e.mk_const(true));
    assert_eq!(e.count_leq(&[], &[e.var(0)]), e.mk_const(true));
    assert_eq!(e.count_leq(&[e.var(0)], &[]), e.not(e.var(0)));

    assert_eq!(e.count_geq(&[], &[]), e.mk_const(true));
    assert_eq!(e.count_geq(&[e.var(0)], &[]), e.mk_const(true));

    assert_eq!(e.count_geq(&[], &[e.var(0)]), e.not(e.var(0)));
}

#[test]
fn test_queens() {
    let e = BDDEnv::new();

    let n_str = env::var("QUEENS").unwrap_or_else(|_| "4".into());

    let n: usize = n_str.parse().unwrap();

    // every row must contain exactly one queen
    let row_expr = (0..n)
        .map(|i| (0..n).map(|j| e.var(j + i * n)).collect::<Vec<_>>())
        .map(|ref c| e.exn(c, 1))
        .fold(e.mk_const(true), |ref acc, ref k| {
            e.and(acc.clone(), k.clone())
        });

    // every column must contain exactly one queen
    let col_expr = (0..n)
        .map(|i| (0..n).map(|j| e.var(j * n + i)).collect::<Vec<_>>())
        .map(|ref c| e.exn(c, 1))
        .fold(e.mk_const(true), |ref acc, ref k| {
            e.and(acc.clone(), k.clone())
        });

    let diag_expr_hl = (0..n)
        .map(|i| {
            (0..=(n - i))
                .map(|j| e.var(i + (j * (n + 1))))
                .collect::<Vec<_>>()
        })
        .map(|ref c| e.amn(c, 1))
        .fold(e.mk_const(true), |ref acc, ref k| {
            e.and(acc.clone(), k.clone())
        });

    // skip the first, as this is already covered by the previous expression
    let diag_expr_vl = (1..n)
        .map(|i| {
            (0..=(n - i))
                .map(|j| e.var((i * n) + (j * (n + 1))))
                .collect::<Vec<_>>()
        })
        .map(|ref c| e.amn(c, 1))
        .fold(e.mk_const(true), |ref acc, ref k| {
            e.and(acc.clone(), k.clone())
        });

    let diag_expr_hr = (0..n)
        .map(|i| {
            (0..=i)
                .map(|j| e.var(i + (j * (n - 1))))
                .collect::<Vec<_>>()
        })
        .map(|ref c| e.amn(c, 1))
        .fold(e.mk_const(true), |ref acc, ref k| {
            e.and(acc.clone(), k.clone())
        });

    // skip the first, as this is already covered by the previous expression
    let diag_expr_vr = (1..n)
        .map(|i| {
            (0..=i)
                .map(|j| e.var((i * n) + (j * (n - 1))))
                .collect::<Vec<_>>()
        })
        .map(|ref c| e.amn(c, 1))
        .fold(e.mk_const(true), |ref acc, ref k| {
            e.and(acc.clone(), k.clone())
        });

    let expr_list: Vec<BDD> = vec![
        row_expr,
        col_expr,
        diag_expr_hl,
        diag_expr_vl,
        diag_expr_hr,
        diag_expr_vr,
    ];

    let expr_comb = expr_list
        .iter()
        .fold(e.mk_const(true), |ref acc, k| e.and(acc.clone(), k.clone()));

    // duplicates tested in hash.rs
    assert_eq!(e.duplicates(expr_comb.clone()), 0);

    let model = e.model(expr_comb.clone());

    // only retain the queens
    let queens: Vec<usize> = (0..(n * n))
        .filter(|&i| e.infer(model.clone(), i).1)
        .collect();

    dbg!(&queens);

    assert_eq!(queens.len(), n);

    println!("size of environment: {} nodes", e.size());

    let mut f = File::create(format!("n_queens_{}.dot", n)).unwrap();

    let graph = BDDGraph::new(&expr_comb, TruthTableEntry::Any);

    graph.render_dot(&mut f).expect("failed to render dot");
}

#[test]
fn test_basic_syntax_1() {
    let e1 = bdd!(a | -a).unwrap();
    let e2 = bdd!(a | b | c).unwrap();
    let e3 = bdd!(false).unwrap();

    println!("{:#?}\n{:#?}\n{:#?}", e1, e2, e3);
}

#[test]
fn test_infer() {
    let e = BDDEnv::new();
    let (a, b) = (e.var(0), e.var(1));

    assert_eq!(e.infer(b.clone(), 1), (true, true));
    assert_eq!(e.infer(e.not(b.clone()), 1), (true, false));
    assert_eq!(e.infer(e.or(a.clone(), b.clone()), 1), (false, false));

    let a_and_not_b = e.and(a, e.not(b));
    assert_eq!(e.infer(a_and_not_b.clone(), 0), (true, true));
    assert_eq!(e.infer(a_and_not_b.clone(), 1), (true, false));
    assert_eq!(e.infer(a_and_not_b, 2), (false, false));

    assert_eq!(e.infer(e.mk_const(true), 0), (false, false));
    assert_eq!(e.infer(e.mk_const(false), 0), (true, true));
}

#[test]
#[should_panic(expected = "different environment")]
fn test_and_rejects_other_environment() {
    let (e1, e2) = (BDDEnv::new(), BDDEnv::new());
    e1.and(e1.var(0), e2.var(5));
}

#[test]
#[should_panic(expected = "different environment")]
fn test_duplicates_rejects_other_environment() {
    let (e1, e2) = (BDDEnv::<usize>::new(), BDDEnv::new());
    e1.duplicates(e2.var(5));
}

#[test]
fn test_xor_and_eq_match_their_definitions() {
    let e = BDDEnv::new();
    let (a, b, c) = (e.var(0), e.var(1), e.var(2));
    let mut operands = vec![e.mk_const(false), e.mk_const(true), a.clone(), b.clone()];
    operands.extend([
        e.and(a.clone(), b.clone()),
        e.or(b.clone(), c.clone()),
        e.ite(a, c.clone(), b),
        e.not(c),
    ]);

    for x in &operands {
        for y in &operands {
            let differs = e.or(
                e.and(x.clone(), e.not(y.clone())),
                e.and(e.not(x.clone()), y.clone()),
            );
            assert_eq!(e.xor(x.clone(), y.clone()), differs);
            assert_eq!(e.eq(x.clone(), y.clone()), e.not(differs));
        }
    }
}

#[test]
fn test_shared_nodes_are_visited_once() {
    // the parity of 64 variables has 2 nodes per variable, but 2^64 paths
    let e = BDDEnv::new();
    let parity = (0..64).fold(e.mk_const(false), |acc, v| e.xor(acc, e.var(v)));

    assert_eq!(parity.node_list().len(), 2 * 64 + 1);
    assert_eq!(e.duplicates(parity.clone()), 0);
    let retained = e.retain_choice_bottom_up(parity, TruthTableEntry::True);
    assert!(retained.node_list().len() <= 2 * 64 + 1);
}
