use std::fs;
use std::io;
use std::rc::Rc;

use rsbdd::bdd::BDDEnv;
use rsbdd::parser::ParsedFormula;
use rsbdd::prover::{Outcome, Prover};

fn prove(formula: &str) -> io::Result<Outcome> {
    let parsed = ParsedFormula::parse(Rc::new(BDDEnv::new()), &mut formula.as_bytes(), None)?;
    Prover::prove(&parsed, false)
}

fn is_theorem(formula: &str) -> io::Result<bool> {
    Ok(matches!(prove(formula)?, Outcome::Proven(..)))
}

fn is_not_theorem(formula: &str) -> io::Result<bool> {
    Ok(matches!(prove(formula)?, Outcome::Disproven(_)))
}

/// Problems from Pelletier, "Seventy-five problems for testing automatic theorem provers" (1986)
#[test]
fn test_pelletier() -> io::Result<()> {
    let problems = [
        "(p => q) <=> (-q => -p)",
        "((p <=> q) <=> r) <=> (p <=> (q <=> r))",
        "exists y # forall x # (f(y) => f(x))",
        "exists x # forall y, z # ((p(y) => q(z)) => (p(x) => q(x)))",
        "(forall x, y # exists z # forall w # ((p(x) & q(y)) => (r(z) & s(w)))) => \
            ((exists x, y # (p(x) & q(y))) => exists z # r(z))",
        "((exists x # (p => f(x))) & (exists x # (f(x) => p))) => exists x # (p <=> f(x))",
        "-(exists x # forall y # (f(y, x) <=> -f(y, y)))",
        "(forall x, y # (q(x, y) <=> forall z # (f(z, x) <=> f(z, y)))) => forall x, y # (q(x, y) <=> q(y, x))",
        "((a = b | c = d) & (a = c | b = d)) => (a = d | b = c)",
        "(exists z, w # forall x, y # (f(x, y) <=> (x = z & y = w))) => \
            exists z # forall x # ((exists w # forall y # (f(x, y) <=> y = w)) <=> x = z)",
        "(forall x, y, z # f(x, f(y, z)) = f(f(x, y), z)) => \
            forall x, y, z, w # f(x, f(y, f(z, w))) = f(f(f(x, y), z), w)",
    ];
    for problem in problems {
        assert!(is_theorem(problem)?, "{problem}");
    }
    Ok(())
}

/// Andrews' challenge, Pelletier problem 34, which needs many more steps than the other problems
#[test]
#[cfg_attr(debug_assertions, ignore)]
fn test_andrews_challenge() -> io::Result<()> {
    assert!(is_theorem(
        "((exists x # forall y # (p(x) <=> p(y))) <=> ((exists x # q(x)) <=> (forall y # q(y)))) <=> \
            ((exists x # forall y # (q(x) <=> q(y))) <=> ((exists x # p(x)) <=> (forall y # p(y))))"
    )?);
    Ok(())
}

#[test]
fn test_not_theorems() -> io::Result<()> {
    for formula in [
        "(forall x # p(x)) <=> p(A)",
        "exists x, y # -(x = y)",
        "(exists x # p(x)) => forall x # p(x)",
        "a & -a",
    ] {
        assert!(is_not_theorem(formula)?, "{formula}");
    }
    Ok(())
}

#[test]
fn test_countermodels() -> io::Result<()> {
    let countermodel = |formula: &str| -> io::Result<Vec<String>> {
        match prove(formula)? {
            Outcome::Disproven(Some(model)) => {
                Ok(model.to_string().lines().map(String::from).collect())
            }
            _ => panic!("no countermodel of {formula}"),
        }
    };
    assert_eq!(
        countermodel("(exists y # p(y)) => (forall y # p(y))")?,
        ["domain: e1, e2", "p(e1)", "-p(e2)", "sk1 = e1", "sk2 = e2"]
    );
    assert_eq!(countermodel("exists x, y # -(x = y)")?, ["domain: e1"]);
    let five = "(exists a, b, c, d, e # -(a = b) & -(a = c) & -(a = d) & -(a = e) & -(b = c) & -(b = d) & \
        -(b = e) & -(c = d) & -(c = e) & -(d = e)) => exists x, y # p(x) <=> -p(y)";
    assert_eq!(countermodel(five)?[0], "domain: e1, e2, e3, e4, e5");
    let group = "((forall x, y, z # m(m(x, y), z) = m(x, m(y, z))) & (forall x # m(e, x) = x & m(x, e) = x) & \
        (forall x # m(i(x), x) = e & m(x, i(x)) = e)) => forall x, y # m(x, y) = m(y, x)";
    assert_eq!(countermodel(group)?[0], "domain: e1, e2, e3, e4, e5, e6");
    assert_eq!(
        countermodel("(forall x # f(f(x)) = x) => forall x # f(x) = x")?,
        ["domain: e1, e2", "f(e1) = e2", "f(e2) = e1", "sk2 = e1"]
    );
    assert_eq!(
        countermodel("p(A) -> true; p(B)")?,
        ["domain: e1, e2", "p(e1)", "-p(e2)", "A = e1", "B = e2"]
    );
    Ok(())
}

#[test]
fn test_examples() -> io::Result<()> {
    for example in [
        "fol/barber.txt",
        "fol/boolean_group.txt",
        "fol/dreadbury.txt",
        "fol/drinker.txt",
        "fol/steamroller.txt",
        "right_identity.txt",
        "group.txt",
    ] {
        let formula = fs::read_to_string(format!("examples/{example}"))?;
        assert!(is_theorem(&formula)?, "{example}");
    }
    Ok(())
}

/// Formulas valid in finite mode that are theorems of `--prove`, and one that is not valid in finite mode
#[test]
fn test_compatibility() -> io::Result<()> {
    let plus = "sum y # plus(_0, y) -> y; sum x, y # plus(suc(x), y) -> suc(plus(x, y));";
    for formula in [
        "p(A) -> true; -p(B)",
        "is_nat(_0) -> true; sum n # is_nat(suc(n)) -> is_nat(n); is_nat(suc(_0)) & -is_nat(A)",
        "sum x # p(x) -> q(x); p(A) -> r; p(A) <=> (q(A) & r)",
        "[a, b] = 1 => (a ^ b)",
        "[a] <= [a, b]",
        "forall x # ([p(x), q(x)] = 1 => (p(x) ^ q(x)))",
        "(p(A) & -p(B))[p(_) := q(_)] <=> (q(A) & -q(B))",
        "exists p(_) # p(A)",
        "(lfp X # a | X) <=> a",
        "sum x # f(x) -> h(x); h(A) -> B; f(A) = B",
        "e(A, B) -> true; sum x, y # r(x, y) -> e(x, y) | exists z # e(x, z) & r(z, y); r(A, B)",
        &format!("{plus} induct x # plus(x, _0) = x; forall x # plus(x, _0) = x"),
    ] {
        assert!(is_theorem(formula)?, "{formula}");
    }
    assert!(is_not_theorem(
        "sum x # p(x) -> q(x); p(A) -> r; q(A) <=> r"
    )?);
    Ok(())
}

#[test]
fn test_unsupported() {
    assert!(prove("p(A) -> true; forall x # [p(x)] = 1").is_err());
}

/// Typed formulas: declared types, typed binders and polymorphic signatures
#[test]
fn test_types() -> io::Result<()> {
    let theorems = [
        // PUZ139_1: the mixture of syrups is a syrup
        "let beverage, syrup: type; let coffee: beverage; let vanilla, caramel: syrup; \
         let mixture: pi T # (T, syrup) -> T; let awake: (beverage) -> bool; \
         (forall s: syrup # awake(mixture(beverage, coffee, s))) => \
         awake(mixture(beverage, coffee, mixture(syrup, caramel, vanilla)))",
        "let a: type; let c: a; let id: pi T # (T) -> T; (forall x: a # id(a, x) = x) => id(a, c) = c",
        "let list: (type) -> type; let nil: pi T # list(T); forall T: type # exists l: list(T) # l = nil(T)",
        // every type has an element
        "let a: type; let p: (a) -> bool; (forall x: a # p(x)) => exists x: a # p(x)",
    ];
    for formula in theorems {
        assert!(is_theorem(formula)?, "{formula}");
    }
    let not_theorems = [
        // the untyped formula is a theorem: a type with one element does not make every type a singleton
        "let a, b: type; let c: b; (forall x: a, y: a # x = y) => -(exists x: b, y: b # -(x = y))",
        // the axiom is about mixtures of coffee, not coffee itself
        "let beverage, syrup: type; let coffee: beverage; let awake: (beverage) -> bool; \
         let mixture: pi T # (T, syrup) -> T; \
         (forall s: syrup # awake(mixture(beverage, coffee, s))) => awake(coffee)",
    ];
    for formula in not_theorems {
        assert!(is_not_theorem(formula)?, "{formula}");
    }
    Ok(())
}

/// A term variable ranges over the elements of the domain, so it never stands for `true` or an atom `p(..)`
#[test]
fn test_variables_are_not_truth_values() -> io::Result<()> {
    for formula in [
        "(forall y, z # y = z) & p(A) => p(A)",
        "(forall y # y = A) & p(A) => p(B)",
        "(forall x, y # x = y) => (p(A) <=> p(B))",
    ] {
        assert!(is_theorem(formula)?, "{formula}");
    }
    for formula in [
        "(forall x, y, z # (x = z) | (y = x) | p(y)) & (forall y # -p(y) | -p(y)) => false",
        "(forall x, y # x = y) => (a => b)",
        // two propositions that are true are not equal names
        "a & b => a = b",
    ] {
        assert!(is_not_theorem(formula)?, "{formula}");
    }
    Ok(())
}

/// Distinct names may be equal if the formula has an equation that holds for every element
#[test]
fn test_unique_names() -> io::Result<()> {
    for formula in [
        "(forall x, y # x = y) => (p(A) => -p(B))",
        "(forall x # x = C) => (p(A) => -p(B))",
        "(forall x # f(x) = x & f(x) = C) => (p(A) => -p(B))",
        // the axioms `![X,Y]: X = Y` and `p(a)` with the conjecture `~p(b)` in TPTP
        "((forall x, y # x = y) & p(a)) => -p(b)",
    ] {
        assert!(is_not_theorem(formula)?, "{formula}");
    }
    for formula in [
        "p(A) -> true; -p(B)",
        "p(A) -> true; (exists x # x = C) & -p(B)",
        "p(A) -> true; (forall x # x = C) => p(B)",
    ] {
        assert!(is_theorem(formula)?, "{formula}");
    }
    Ok(())
}

/// Counting, fixed points and atom quantifiers compare terms by name, so they may not compare a variable of the proof,
/// or names that an equation of the formula may identify
#[test]
fn test_comparisons_by_name() -> io::Result<()> {
    for formula in [
        "forall x # [x = A] = 0",
        "forall x # [f(x) = f(A)] = 0",
        "forall x # (lfp X # x = A | X) <=> false",
        "forall x # exists p(_) # p(x) & -p(A)",
        "forall x # exists p(A) # p(A) & -p(x)",
        "sum x # p(x) -> [x = A] = 1; p(A)",
        "A = B => [A = B] = 0",
        "A = B => exists p(_) # p(A) & -p(B)",
        "p(A) -> true; A = B => [p(B)] = 0",
        "(forall x, y # x = y) => [A = B] = 0",
    ] {
        assert!(prove(formula).is_err(), "{formula}");
    }
    for formula in [
        "[A = B] = 0",
        "forall x # [x = x] = 1",
        "forall x # [q(x, A) = q(x, A)] = 1",
        "forall x # exists p(_) # p(x)",
        "forall x # exists p(x, _) # p(x, A) & -p(x, B)",
        "forall x # [p(x), p(A)] = 1 => (p(x) ^ p(A))",
        "A = B => (forall x # [p(x)] = 1 => p(x))",
    ] {
        assert!(is_theorem(formula)?, "{formula}");
    }
    Ok(())
}

/// A formula over the predicate `p`, the constants `A` and `B` and the variables `x0, x1, ..`
enum Formula {
    P(usize),
    Equal(usize, usize),
    Not(Box<Self>),
    Binary(&'static str, Box<Self>, Box<Self>),
    Quantifier(bool, usize, Box<Self>),
}

impl Formula {
    /// The names of the terms: the constants, followed by the variables
    const TERMS: [&'static str; 5] = ["A", "B", "x0", "x1", "x2"];

    /// The number of equations in the formula
    fn equations(&self) -> usize {
        match self {
            Self::P(_) => 0,
            Self::Equal(..) => 1,
            Self::Not(f) | Self::Quantifier(_, _, f) => f.equations(),
            Self::Binary(_, l, r) => l.equations() + r.equations(),
        }
    }

    /// A formula in which the variables `x0, .., x(bound - 1)` are bound, from a generator of numbers below `n`
    fn random(next: &mut impl FnMut(usize) -> usize, bound: usize, depth: usize) -> Self {
        let choice = if depth == 0 { next(2) } else { next(7) };
        match choice {
            0 => Self::P(next(2 + bound)),
            1 => Self::Equal(next(2 + bound), next(2 + bound)),
            2 => Self::Not(Box::new(Self::random(next, bound, depth - 1))),
            3 | 4 if bound < Self::TERMS.len() - 2 => Self::Quantifier(
                next(2) == 0,
                bound,
                Box::new(Self::random(next, bound + 1, depth - 1)),
            ),
            _ => Self::Binary(
                ["&", "|", "=>", "<=>"][next(4)],
                Box::new(Self::random(next, bound, depth - 1)),
                Box::new(Self::random(next, bound, depth - 1)),
            ),
        }
    }

    /// The truth value over the domain `0..n`, where `p` holds for the bits of `p`
    fn holds(&self, n: usize, p: usize, values: &mut [usize; 5]) -> bool {
        match self {
            Self::P(t) => p >> values[*t] & 1 == 1,
            Self::Equal(l, r) => values[*l] == values[*r],
            Self::Not(f) => !f.holds(n, p, values),
            Self::Binary(op, l, r) => {
                let (l, r) = (l.holds(n, p, values), r.holds(n, p, values));
                match *op {
                    "&" => l && r,
                    "|" => l || r,
                    "=>" => !l || r,
                    _ => l == r,
                }
            }
            Self::Quantifier(forall, x, f) => {
                let mut instance = |i| {
                    values[2 + x] = i;
                    f.holds(n, p, values)
                };
                if *forall {
                    (0..n).all(&mut instance)
                } else {
                    (0..n).any(&mut instance)
                }
            }
        }
    }

    /// Whether the formula holds in every model. With one unary predicate, two constants and three variables, only
    /// the constants and up to three other elements inside and outside `p` can be told apart.
    fn valid(&self) -> bool {
        (1..=8).all(|n| {
            // elements are interchangeable, so `p` holds for the first `k` elements
            (0..=n).all(|k| {
                (0..n).all(|a| (0..n).all(|b| self.holds(n, (1 << k) - 1, &mut [a, b, 0, 0, 0])))
            })
        })
    }
}

impl std::fmt::Display for Formula {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::P(t) => write!(f, "p({})", Self::TERMS[*t]),
            Self::Equal(l, r) => write!(f, "({} = {})", Self::TERMS[*l], Self::TERMS[*r]),
            Self::Not(g) => write!(f, "-({g})"),
            Self::Binary(op, l, r) => write!(f, "({l} {op} {r})"),
            Self::Quantifier(forall, x, g) => {
                let q = if *forall { "forall" } else { "exists" };
                write!(f, "({q} x{x} # {g})")
            }
        }
    }
}

/// The verdicts of random formulas agree with an enumeration of their models. Formulas with more than one equation are
/// skipped, as the search does not terminate on some of them, such as `(forall x # x = A | x = B) => p(B)`.
#[test]
fn test_random_formulas() -> io::Result<()> {
    let mut state = 1_u64;
    let mut next = |n: usize| {
        // xorshift64 (Marsaglia, 2003)
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 33) as usize % n
    };
    let (mut theorems, mut others) = (0, 0);
    for _ in 0..1500 {
        // implications with quantified premises give more theorems than formulas of a random shape
        let formula = Formula::Binary(
            "=>",
            Box::new(Formula::Quantifier(
                true,
                0,
                Box::new(Formula::random(&mut next, 1, 3)),
            )),
            Box::new(Formula::random(&mut next, 0, 3)),
        );
        if formula.equations() > 1 {
            continue;
        }
        match (prove(&formula.to_string())?, formula.valid()) {
            (Outcome::Proven(..), true) => theorems += 1,
            (Outcome::Disproven(_), false) => others += 1,
            (Outcome::Proven(..), false) => panic!("{formula} is not a theorem"),
            (Outcome::Disproven(_), true) => panic!("{formula} is a theorem"),
            (Outcome::Unknown, _) => panic!("no verdict of {formula}"),
        }
    }
    assert!(theorems > 100 && others > 100, "{theorems}, {others}");
    Ok(())
}

/// The values of the variables of the existential quantifiers of proven goals
#[test]
fn test_witness_values() -> io::Result<()> {
    let cases: [(&str, &[&str]); 16] = [
        ("p(A) => exists x # p(x)", &["x = A"]),
        (
            "p(A) & q(B) => exists x, y # p(x) & q(y)",
            &["x = A, y = B"],
        ),
        (
            "p(A) | q(B) => exists x, y # p(x) | q(y)",
            &["x = A, y = B"],
        ),
        ("p(A) | p(B) => exists x # p(x)", &["x = B or x = A"]),
        ("p(A) & (p(B) | p(C)) => exists x # p(x)", &["x = A"]),
        (
            "p(A) | q(B) => (exists x # p(x)) | (exists y # q(y))",
            &["x = A", "y = B"],
        ),
        (
            "exists x # d(x) => forall y # d(y)",
            &["x = _ or x = sk2(_)"],
        ),
        // the matches of rewriting with a universal clause of the negated goal
        (
            "exists x # -p(x) | (p(A) & p(f(B)))",
            &["x = A or x = f(B)"],
        ),
        (
            "exists x # -(f(x) = g(x)) | ((f(A) = g(A)) & (f(B) = g(B)))",
            &["x = A or x = B"],
        ),
        (
            "(forall x # f(g(x)) = x) & p(f(g(C))) => exists x # p(x)",
            &["x = C"],
        ),
        (
            "(forall x # r(x, f(x))) => exists x # exists y # r(x, y)",
            &["x = _, y = f(_)"],
        ),
        ("forall x # exists y # y = f(x)", &["y = f(sk1)"]),
        (
            "sum x # add(x, Zero) -> x;\nexists x # add(x, Zero) = A",
            &["x = A"],
        ),
        // no value is asked for
        ("(forall x # p(x)) => p(A)", &[]),
        ("q(A) => exists a, x # a & q(x)", &[]),
        ("exists p(_) # p(A) & -p(B)", &["p(A)"]),
    ];
    for (formula, expected) in cases {
        let parsed = ParsedFormula::parse(Rc::new(BDDEnv::new()), &mut formula.as_bytes(), None)?;
        let Outcome::Proven(_, witnesses, _) = Prover::prove(&parsed, true)? else {
            panic!("{formula} is not proven");
        };
        let witnesses: Vec<_> = witnesses.iter().map(ToString::to_string).collect();
        assert_eq!(witnesses, expected, "{formula}");
    }
    Ok(())
}

/// What the proof assumes of the Skolem functions in the values of the witnesses
#[test]
fn test_witness_facts() -> io::Result<()> {
    let cases: [(&str, &[&str]); 7] = [
        (
            "(exists x # fox(x) & red(x)) & (exists x # fox(x) & -red(x)) => exists x # red(x)",
            &["fox(sk1)", "red(sk1)"],
        ),
        (
            "(forall x # person(x) => exists y # mother(y, x)) & person(Tim) => exists z # mother(z, Tim)",
            &["-person(x) | mother(sk2(x), x)"],
        ),
        (
            "(exists x # p(x) | q(x)) => exists y # p(y) | q(y)",
            &["p(sk1) | q(sk1)"],
        ),
        // a fact mentions a constant that is not in the witness
        (
            "(exists x, y # r(x, y) & s(y)) => exists z # exists w # r(z, w)",
            &["r(sk1, sk2)", "s(sk2)"],
        ),
        // there is no fact, and the negated quantifier itself is not one
        ("forall x # exists y # y = f(x)", &["sk1 stands for x"]),
        ("exists x # d(x) => forall y # d(y)", &["sk2 stands for y"]),
        ("p(A) => exists x # p(x)", &[]),
    ];
    for (formula, expected) in cases {
        let parsed = ParsedFormula::parse(Rc::new(BDDEnv::new()), &mut formula.as_bytes(), None)?;
        let Outcome::Proven(_, _, facts) = Prover::prove(&parsed, true)? else {
            panic!("{formula} is not proven");
        };
        assert_eq!(facts, expected, "{formula}");
        let Outcome::Proven(_, _, facts) = Prover::prove(&parsed, false)? else {
            panic!("{formula} is not proven");
        };
        assert!(facts.is_empty(), "{formula}");
    }
    Ok(())
}
