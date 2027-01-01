use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::fmt;
use std::io;
use std::ops::Range;
use std::rc::Rc;
use std::time::{Duration, Instant};

use itertools::Itertools;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::NamedSymbol;
use crate::bdd::{BDD, Node};
use crate::model::{Model, find_model, is_expired};
use crate::parser::{BinaryOperator, DomainConstant, ParsedFormula, QuantifierType, SymbolicBDD};
use crate::rewriter::{
    Rewriter, Rule, Substitution, complete, contains, invalid, join, lpo, match_pattern, normalize,
    occurs_as_term, positions, rank, replace, resolve, size, split_rules, subst, term, unify,
};
use crate::stack::with_deep_stack;
use crate::types::{erasable, erase, typing_axioms};

const PROVER_STEPS: usize = 100000;
/// The steps to find a contradiction between the rules alone, after a proof that also uses the goal
const RULE_STEPS: usize = 200;
/// The total steps to prove the goal again without each of the values of its witnesses
const WITNESS_STEPS: usize = 2000;
/// The values are not reduced if there are fewer steps than this for each of them
const MIN_WITNESS_STEPS: usize = 100;
const DISTRIBUTION_LIMIT: usize = 4;
/// The origin of the clauses of the negated goal
const GOAL: &str = "negated goal";

/// The result of a proof attempt
pub enum Outcome {
    /// The formula is valid, with the derivation of the empty clause and the witnesses of the existential quantifiers of
    /// the goal. The last list explains the Skolem functions in the values of the witnesses: what the proof assumes of
    /// them.
    Proven(Vec<String>, Vec<Witness>, Vec<String>),
    /// The formula is not valid: the clauses are saturated without the empty clause, or have a finite countermodel
    Disproven(Option<Model>),
    /// No proof was found within the step, time or memory limit
    Unknown,
}

/// A witness of an existential quantifier of a proven goal
pub enum Witness {
    /// The atoms that are true in a satisfying choice of an atom quantifier
    Atoms(Vec<DomainConstant>),
    /// The alternative values of the variables of `exists xs # f`: the goal also holds if the quantifier is replaced by
    /// the disjunction of `f` for these values. The constant `_` stands for any value.
    Values(Vec<NamedSymbol>, Vec<Vec<DomainConstant>>),
}

impl fmt::Display for Witness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Atoms(atoms) => write!(f, "{}", atoms.iter().join(", ")),
            Self::Values(vars, alternatives) => {
                let mut alternatives = alternatives.iter().map(|values| {
                    vars.iter()
                        .zip(values)
                        .map(|(x, value)| format!("{x} = {value}"))
                        .join(", ")
                });
                write!(f, "{}", alternatives.join(" or "))
            }
        }
    }
}

#[derive(Clone, PartialEq)]
pub(crate) struct Literal {
    pub(crate) positive: bool,
    pub(crate) l: DomainConstant,
    pub(crate) r: DomainConstant,
}

/// The values of the variables of a block of existential quantifiers of the goal, for its index in [`Prover::blocks`]
type Instance = (usize, Vec<DomainConstant>);

#[derive(Clone)]
pub(crate) struct Clause {
    pub(crate) literals: Vec<Literal>,
    pub(crate) vars: Vec<NamedSymbol>,
    origin: &'static str,
    parents: Vec<usize>,
    // the instances of the existential quantifiers of the goal that the clause was derived from, if witnesses are
    // requested
    instances: Vec<Instance>,
}

#[derive(Clone, Default)]
struct Scope {
    terms: Substitution,
    universals: Vec<DomainConstant>,
    booleans: FxHashMap<NamedSymbol, bool>,
    // the block of existential quantifiers of the goal that the formula is directly in
    block: Option<usize>,
}

/// A first-order theorem prover by superposition (Bachmair & Ganzinger, 1994) with a given-clause loop.
///
/// The rules of the formula are axioms, read as in finite mode: a term rule `l -> r` is the equation `l = r` for all
/// values of its variables, and the rules of a predicate are its Clark completion: an application holds if and only if
/// some rule matches it, and the right-hand side of every matching rule holds. If the term rules can be completed,
/// the function symbols that are not defined by a term rule are constructors: distinct constructors are unequal and
/// constructors are injective. Symbols in an equation of the formula are not constructors, as the formula may equate
/// them, and no symbol is a constructor if the formula equates a variable. Counting, fixed points and atom quantifiers are
/// evaluated as in finite mode by the rewriter and the BDD, whose nodes become definitions, and `induct` proves an
/// equation that becomes an axiom.
///
/// The remaining formula is the goal: its negation is Skolemized and converted to clauses together with the axioms,
/// and the formula is proven if the clauses derive the empty clause. If they do not, a finite model of the clauses is a
/// countermodel. A predicate `p(..)` is the equation `p(..) = true`, so all inferences are on equations. Terms and truth
/// values are different sorts: a variable never stands for `p(..)` or `true`, and `p(..)` is only replaced by `true`
/// where it is an atom. The inferences are restricted by the lexicographic path order of the completion, and clauses are
/// simplified by demodulation with oriented unit equations, and by tautology deletion and subsumption.
pub struct Prover {
    clauses: Vec<Clause>,
    variables: FxHashSet<NamedSymbol>,
    precedence: FxHashMap<NamedSymbol, (usize, usize)>,
    top: DomainConstant,
    fresh: usize,
    definitions: Vec<Vec<Literal>>,
    rewriter: Rewriter,
    finite: ParsedFormula,
    // whether quantifiers record witnesses: only while the goal is input, and only if they are requested
    witnessing: bool,
    witnesses: Vec<Witness>,
    // the variables of the outermost existential quantifiers of the goal, each with its variable in the clauses
    blocks: Vec<Vec<(NamedSymbol, NamedSymbol)>>,
    // the Skolem functions and constants, each with the variable it replaces
    skolems: FxHashMap<NamedSymbol, NamedSymbol>,
    // the instances of the last empty clause
    used: Vec<Instance>,
    // the estimated number of bytes used by the clauses, and its limit
    memory: usize,
    deadline: Option<Instant>,
}

impl Prover {
    /// Prove a formula, with the witnesses of the quantifiers that are existential in the goal if `witnesses` is set
    pub fn prove(parsed: &ParsedFormula, witnesses: bool) -> io::Result<Outcome> {
        Self::prove_within(parsed, witnesses, None)
    }

    /// Prove a formula as [`Self::prove`] does, but give up after about `time_limit`. The first half of the time is for
    /// the proof, and the remaining time for a countermodel. The clauses may use as much memory as the limit of the
    /// environment of the formula.
    pub fn prove_within(
        parsed: &ParsedFormula,
        witnesses: bool,
        time_limit: Option<Duration>,
    ) -> io::Result<Outcome> {
        match with_deep_stack(|| Self::prove_formula(parsed, witnesses, time_limit)) {
            Err(e) if e.kind() == io::ErrorKind::TimedOut => Ok(Outcome::Unknown),
            outcome => outcome,
        }
    }

    fn prove_formula(
        parsed: &ParsedFormula,
        witnesses: bool,
        time_limit: Option<Duration>,
    ) -> io::Result<Outcome> {
        // a limit which does not fit in an instant is no limit
        let start = Instant::now();
        let after = |limit: Option<Duration>| limit.and_then(|limit| start.checked_add(limit));
        let deadline = after(time_limit);
        let (rules, goal, universe) = split_rules(parsed)?;
        let mut prover = Self {
            clauses: Vec::new(),
            variables: FxHashSet::default(),
            precedence: FxHashMap::default(),
            top: DomainConstant::Terminal(NamedSymbol {
                name: Rc::new("true".to_string()),
                id: usize::MAX / 2,
            }),
            fresh: 0,
            definitions: Vec::new(),
            rewriter: Rewriter::new(parsed)?.0,
            finite: parsed.clone(),
            witnessing: false,
            witnesses: Vec::new(),
            blocks: Vec::new(),
            skolems: FxHashMap::default(),
            used: Vec::new(),
            memory: 0,
            deadline,
        };

        let no_rules = rules.is_empty();
        let (term_rules, predicate_rules): (Vec<_>, Vec<_>) = rules
            .into_iter()
            .partition(|rule| universe.is_term_rule(rule));
        for rule in &term_rules {
            let equation = SymbolicBDD::binop(
                BinaryOperator::Equals,
                SymbolicBDD::from_term(&rule.lhs),
                rule.rhs.clone(),
            );
            let axiom = SymbolicBDD::Quantifier(
                QuantifierType::Forall,
                rule.vars.clone(),
                Box::new(equation),
            );
            prover.input(&axiom, true, "axiom")?;
        }
        let functors = predicate_rules
            .iter()
            .map(|rule| functor(&rule.lhs))
            .unique();
        for (p, n) in functors {
            let rules: Vec<_> = predicate_rules
                .iter()
                .filter(|rule| functor(&rule.lhs) == (p.clone(), n))
                .collect();
            let definition = prover.completion(&p, n, &rules);
            prover.input(&definition, true, "definition")?;
        }
        let names = prover.clauses.len();
        if let Some(completed) = complete(&term_rules) {
            let mut open: FxHashSet<_> =
                completed.iter().map(|rule| functor(&rule.lhs).0).collect();
            equated(&goal, &mut open);
            let constructors: Vec<_> = universe
                .symbols
                .iter()
                .filter(|(c, _)| !open.contains(c))
                .cloned()
                .sorted_by_key(|(c, n)| (c.id, *n))
                .collect();
            for axiom in prover.unique_names(&constructors) {
                prover.input(&axiom, true, "unique names")?;
            }
        }
        let names = names..prover.clauses.len();
        // without rules, every variable is typed or untyped by the formula itself, so erasing the guards of
        // monotonic types is sound
        let goal = if no_rules && erasable(&goal) {
            erase(&goal)
        } else {
            for axiom in typing_axioms(&parsed.signatures) {
                prover.input(&axiom, true, "type")?;
            }
            goal
        };
        prover.witnessing = witnesses;
        prover.input(&goal, false, GOAL)?;
        prover.witnessing = false;
        prover.check_unique_names(names)?;

        let mut ranks = FxHashMap::default();
        rank(&prover.top, &[], &mut ranks);
        for clause in &prover.clauses {
            for literal in &clause.literals {
                rank(&literal.l, &clause.vars, &mut ranks);
                rank(&literal.r, &clause.vars, &mut ranks);
            }
        }
        prover.precedence = ranks;

        let input = prover.clauses.len();
        let clauses = if prover.blocks.is_empty() {
            Vec::new()
        } else {
            prover.clauses.clone()
        };
        prover.deadline = after(time_limit.map(|limit| limit / 2));
        let outcome = prover.saturate(PROVER_STEPS)?;
        if let Outcome::Proven(proof, ..) = outcome {
            let instances = std::mem::take(&mut prover.used);
            // everything follows from contradictory rules, also if this proof happens to use the goal
            if !no_rules {
                prover.clauses.truncate(input);
                prover.clauses.retain(|c| c.origin != GOAL);
                prover.memory = 0;
                prover.deadline = deadline;
                prover.saturate(RULE_STEPS)?;
            }
            prover.deadline = deadline;
            prover.values(&clauses, instances);
            let facts = prover.facts(&clauses);
            return Ok(Outcome::Proven(proof, prover.witnesses, facts));
        }
        // the derived clauses may use all memory of the limit
        prover.clauses.truncate(input);
        Ok(find_model(&prover.clauses, &prover.top, deadline)
            .map_or(outcome, |model| Outcome::Disproven(Some(model))))
    }

    /// The Clark completion of the rules of a predicate `p` with `n` arguments:
    /// `forall xs # p(xs) <=> (exists vars # xs = args) | .. & (forall vars # xs = args => rhs) & ..`
    fn completion(&mut self, p: &NamedSymbol, n: usize, rules: &[&Rule]) -> SymbolicBDD {
        let xs: Vec<_> = (0..n).map(|_| self.symbol("x".to_string())).collect();
        let matches = |rule: &Rule| {
            let DomainConstant::Application(_, args) = &rule.lhs else {
                return SymbolicBDD::True;
            };
            let equations = xs.iter().zip(args).map(|(x, arg)| {
                SymbolicBDD::binop(
                    BinaryOperator::Equals,
                    SymbolicBDD::Var(x.clone()),
                    SymbolicBDD::from_term(arg),
                )
            });
            join(BinaryOperator::And, equations.collect())
        };
        let quantify =
            |q, rule: &Rule, body| SymbolicBDD::Quantifier(q, rule.vars.clone(), Box::new(body));
        let some = rules
            .iter()
            .map(|rule| quantify(QuantifierType::Exists, rule, matches(rule)))
            .collect();
        let every = rules
            .iter()
            .map(|rule| {
                let implication =
                    SymbolicBDD::binop(BinaryOperator::Implies, matches(rule), rule.rhs.clone());
                quantify(QuantifierType::Forall, rule, implication)
            })
            .collect();
        let atom = SymbolicBDD::from_term(&application(
            p,
            xs.iter().cloned().map(DomainConstant::Terminal).collect(),
        ));
        let body = SymbolicBDD::binop(
            BinaryOperator::And,
            join(BinaryOperator::Or, some),
            join(BinaryOperator::And, every),
        );
        SymbolicBDD::Quantifier(
            QuantifierType::Forall,
            xs,
            Box::new(SymbolicBDD::binop(BinaryOperator::Iff, atom, body)),
        )
    }

    /// Remove the axioms of unique names if the negated goal has an equation with a variable as an operand, such as
    /// `forall x # x = A`, which may equate any names. An equation without such a variable only equates terms with
    /// symbols that are not constructors.
    ///
    /// The constructs evaluated as in finite mode assume that names are unique without these axioms, so they are not
    /// supported if they compare names and the negated goal has any equation.
    fn check_unique_names(&mut self, axioms: Range<usize>) -> io::Result<()> {
        let is_variable = |clause: &Clause, t: &DomainConstant| matches!(t, DomainConstant::Terminal(v) if clause.vars.contains(v));
        let equations: Vec<_> = self.clauses[axioms.end..]
            .iter()
            .filter(|clause| clause.origin == GOAL)
            .flat_map(|clause| clause.literals.iter().map(move |l| (clause, l)))
            .filter(|(_, l)| l.positive && !self.is_atom(l))
            .collect();
        if self.rewriter.compared_names() && !equations.is_empty() {
            return Err(invalid(
                "the formula has an equation that may equate the names compared by counting, a fixed point or an atom \
                 quantifier, which is not supported in a first-order proof",
            ));
        }
        if equations
            .iter()
            .any(|(clause, l)| is_variable(clause, &l.l) || is_variable(clause, &l.r))
        {
            self.clauses.drain(axioms);
        }
        Ok(())
    }

    /// Whether a literal is a predicate `p(..) = true` instead of an equation between terms
    fn is_atom(&self, literal: &Literal) -> bool {
        literal.r == self.top
    }

    /// The axioms of unique names for constructors: distinct constructors are unequal, and constructors are injective
    fn unique_names(&mut self, constructors: &[(NamedSymbol, usize)]) -> Vec<SymbolicBDD> {
        let mut vars = |n: usize| -> Vec<NamedSymbol> {
            (0..n).map(|_| self.symbol("x".to_string())).collect()
        };
        let mut axioms = Vec::new();
        for (i, (c, m)) in constructors.iter().enumerate() {
            let (xs, ys) = (vars(*m), vars(*m));
            let c_xs = application(
                c,
                xs.iter().cloned().map(DomainConstant::Terminal).collect(),
            );
            if *m > 0 {
                let c_ys = application(
                    c,
                    ys.iter().cloned().map(DomainConstant::Terminal).collect(),
                );
                let arguments = xs.iter().zip(&ys).map(|(x, y)| {
                    SymbolicBDD::binop(
                        BinaryOperator::Equals,
                        SymbolicBDD::Var(x.clone()),
                        SymbolicBDD::Var(y.clone()),
                    )
                });
                let injective = SymbolicBDD::binop(
                    BinaryOperator::Implies,
                    SymbolicBDD::binop(
                        BinaryOperator::Equals,
                        SymbolicBDD::from_term(&c_xs),
                        SymbolicBDD::from_term(&c_ys),
                    ),
                    join(BinaryOperator::And, arguments.collect()),
                );
                axioms.push(SymbolicBDD::Quantifier(
                    QuantifierType::Forall,
                    [xs.clone(), ys].concat(),
                    Box::new(injective),
                ));
            }
            for (d, n) in &constructors[i + 1..] {
                let zs = vars(*n);
                let d_zs = application(
                    d,
                    zs.iter().cloned().map(DomainConstant::Terminal).collect(),
                );
                let distinct = SymbolicBDD::Not(Box::new(SymbolicBDD::binop(
                    BinaryOperator::Equals,
                    SymbolicBDD::from_term(&c_xs),
                    SymbolicBDD::from_term(&d_zs),
                )));
                axioms.push(SymbolicBDD::Quantifier(
                    QuantifierType::Forall,
                    [xs.clone(), zs].concat(),
                    Box::new(distinct),
                ));
            }
        }
        axioms
    }

    /// Add the clauses of a formula, or of its negation
    fn input(
        &mut self,
        formula: &SymbolicBDD,
        positive: bool,
        origin: &'static str,
    ) -> io::Result<()> {
        let nnf = self.nnf(formula, positive, &Scope::default())?;
        for literals in nnf.into_iter().chain(std::mem::take(&mut self.definitions)) {
            let instances = self.quantified(&literals);
            self.add(literals, origin, vec![], instances);
        }
        Ok(())
    }

    /// The clauses of the negation normal form of a formula (or its negation), with Skolemized existentials
    fn nnf(
        &mut self,
        f: &SymbolicBDD,
        positive: bool,
        scope: &Scope,
    ) -> io::Result<Vec<Vec<Literal>>> {
        use BinaryOperator::{And, Equals, Iff, Implies, ImpliesInv, Nand, Nor, Or, Xor};
        if is_expired(self.deadline) {
            return Err(io::ErrorKind::TimedOut.into());
        }
        let literal = |l: DomainConstant, r: DomainConstant| vec![vec![Literal { positive, l, r }]];

        Ok(match f {
            SymbolicBDD::True | SymbolicBDD::False => {
                if matches!(f, SymbolicBDD::True) == positive {
                    vec![]
                } else {
                    vec![vec![]]
                }
            }
            SymbolicBDD::Var(v) if scope.booleans.contains_key(v) => {
                let value = if scope.booleans[v] {
                    SymbolicBDD::True
                } else {
                    SymbolicBDD::False
                };
                self.nnf(&value, positive, scope)?
            }
            SymbolicBDD::Var(_) | SymbolicBDD::RuleApplication(_) => {
                literal(term(f, &scope.terms)?, self.top.clone())
            }
            SymbolicBDD::BinaryOp(Equals, l, r) => {
                literal(term(l, &scope.terms)?, term(r, &scope.terms)?)
            }
            SymbolicBDD::Not(g) => self.nnf(g, !positive, scope)?,
            SymbolicBDD::BinaryOp(op @ (And | Or | Nand | Nor), a, b) => {
                let positive_child = matches!(op, And | Or) == positive;
                let a = self.nnf(a, positive_child, scope)?;
                let b = self.nnf(b, positive_child, scope)?;
                self.combine(matches!(op, And | Nor) == positive, a, b)
            }
            SymbolicBDD::BinaryOp(op @ (Implies | ImpliesInv), a, b) => {
                let (a, b) = if *op == Implies { (a, b) } else { (b, a) };
                let a = self.nnf(a, !positive, scope)?;
                let b = self.nnf(b, positive, scope)?;
                self.combine(!positive, a, b)
            }
            SymbolicBDD::BinaryOp(op @ (Iff | Xor), a, b) => {
                let positive = (*op == Iff) == positive;
                let forward = SymbolicBDD::binop(Implies, a.as_ref().clone(), b.as_ref().clone());
                let backward = SymbolicBDD::binop(Implies, b.as_ref().clone(), a.as_ref().clone());
                self.nnf(&SymbolicBDD::binop(And, forward, backward), positive, scope)?
            }
            SymbolicBDD::Ite(c, t, e) => {
                let then = SymbolicBDD::binop(Implies, c.as_ref().clone(), t.as_ref().clone());
                let otherwise = SymbolicBDD::binop(Or, c.as_ref().clone(), e.as_ref().clone());
                self.nnf(&SymbolicBDD::binop(And, then, otherwise), positive, scope)?
            }
            SymbolicBDD::Quantifier(
                q @ (QuantifierType::Forall | QuantifierType::Exists),
                vars,
                body,
            ) => {
                let mut scope = scope.clone();
                let Some((v, rest)) = vars.split_first() else {
                    // the block goes on in `exists x # exists y # ..`
                    if !matches!(body.as_ref(), SymbolicBDD::Quantifier(inner, ..) if inner == q) {
                        scope.block = None;
                    }
                    return self.nnf(body, positive, &scope);
                };
                let rest = SymbolicBDD::Quantifier(*q, rest.to_vec(), body.clone());
                let universal = (*q == QuantifierType::Forall) == positive;
                if !occurs_as_term(body, v) {
                    // both values of a boolean variable are clauses, so the values of the other variables may differ
                    scope.block = None;
                    scope.booleans.insert(v.clone(), true);
                    let a = self.nnf(&rest, positive, &scope)?;
                    scope.booleans.insert(v.clone(), false);
                    let b = self.nnf(&rest, positive, &scope)?;
                    return Ok(self.combine(universal, a, b));
                }
                let symbol = self.symbol(if universal {
                    v.name.to_string()
                } else {
                    format!("sk{}", self.fresh + 1)
                });
                // a `forall` that is universal in the clauses, such as a fact `(forall x # ..) => ..`, asks for no value
                if self.witnessing
                    && *q == QuantifierType::Exists
                    && universal
                    && scope.universals.is_empty()
                    && scope.booleans.is_empty()
                {
                    scope.block = Some(self.blocks.len());
                    self.blocks.push(Vec::new());
                }
                if let Some(block) = scope.block {
                    self.blocks[block].push((v.clone(), symbol.clone()));
                }
                if !universal {
                    self.skolems.insert(symbol.clone(), v.clone());
                }
                let value = if universal {
                    self.variables.insert(symbol.clone());
                    DomainConstant::Terminal(symbol)
                } else if scope.universals.is_empty() {
                    DomainConstant::Terminal(symbol)
                } else {
                    DomainConstant::Application(symbol, scope.universals.clone())
                };
                if universal {
                    scope.universals.push(value.clone());
                }
                scope.terms.insert(v.clone(), value);
                self.nnf(&rest, positive, &scope)?
            }
            SymbolicBDD::CountableConst(..)
            | SymbolicBDD::CountableVariable(..)
            | SymbolicBDD::AtomQuantifier(..)
            | SymbolicBDD::FixedPoint(..) => self.finite(f, positive, scope)?,
            SymbolicBDD::Quantifier(QuantifierType::Induction, vars, body) => {
                let proven = self.rewriter.expand(f, &scope.terms)?;
                if proven == SymbolicBDD::True {
                    let lemma =
                        SymbolicBDD::Quantifier(QuantifierType::Forall, vars.clone(), body.clone());
                    let clauses = self.nnf(&lemma, true, scope)?;
                    self.definitions.extend(clauses);
                }
                self.nnf(&proven, positive, scope)?
            }
            other => {
                return Err(invalid(format!(
                    "{other} is not supported in a first-order proof"
                )));
            }
        })
    }

    /// The clauses of a formula evaluated as in finite mode: the rewriter grounds it and the BDD decides it. Every node
    /// of the BDD is named by a new atom with its definition `node <=> if v then hi else lo`.
    fn finite(
        &mut self,
        f: &SymbolicBDD,
        positive: bool,
        scope: &Scope,
    ) -> io::Result<Vec<Vec<Literal>>> {
        if self.applies_rule_to_variable(f, scope) {
            return Err(invalid(format!(
                "{f} applies a rule to a variable, which is not supported in a first-order proof"
            )));
        }
        let mut finite = self.finite.clone();
        self.rewriter
            .set_unknowns(scope.terms.values().map(|t| functor(t).0));
        let mut ground = self.rewriter.expand(f, &scope.terms)?;
        for (v, value) in &scope.booleans {
            let value = if *value {
                SymbolicBDD::True
            } else {
                SymbolicBDD::False
            };
            ground = finite.replace_var(&ground, v, &value);
        }
        let bdd = match ground {
            // an atom quantifier that is existential in the goal (universal in the clauses of the negated goal) without
            // universal variables has a witness: a choice of its atoms that satisfies the body, or falsifies it for
            // `forall`
            SymbolicBDD::Quantifier(
                q @ (QuantifierType::Exists | QuantifierType::Forall),
                vars,
                body,
            ) if self.witnessing
                && matches!(f, SymbolicBDD::AtomQuantifier(..))
                && (q == QuantifierType::Forall) == positive
                && scope.universals.is_empty() =>
            {
                finite.bdd = *body;
                let body = finite.try_eval()?;
                if q == QuantifierType::Exists {
                    self.witness(&body, &vars);
                    finite.env.exists(vars, body)
                } else {
                    self.witness(&finite.env.not(body.clone()), &vars);
                    finite.env.all(vars, body)
                }
            }
            ground => {
                finite.bdd = ground;
                finite.try_eval()?
            }
        };
        let root = self.definition(&bdd, scope, &mut FxHashMap::default())?;
        self.nnf(&root, positive, scope)
    }

    /// The atom of a BDD variable: the ground application the rewriter introduced it for, or the variable itself
    fn atom(&self, v: &NamedSymbol) -> DomainConstant {
        self.rewriter
            .atom_of(v)
            .cloned()
            .unwrap_or_else(|| DomainConstant::Terminal(v.clone()))
    }

    /// Record the atoms of `vars` that are true on a path of a satisfiable BDD to `true` as a witness
    fn witness(&mut self, bdd: &BDD<NamedSymbol>, vars: &[NamedSymbol]) {
        if bdd.is_false() {
            return;
        }
        let vars: FxHashSet<_> = vars.iter().collect();
        let mut atoms = Vec::new();
        let mut node = bdd.clone();
        while let Node::Choice(hi, v, lo) = node.node() {
            node = if hi.is_false() {
                lo
            } else {
                if vars.contains(&v) {
                    atoms.push(self.atom(&v));
                }
                hi
            };
        }
        self.witnesses.push(Witness::Atoms(atoms));
    }

    /// The blocks of existential quantifiers whose variables occur in the literals of a clause of the goal
    fn quantified(&self, literals: &[Literal]) -> Vec<Instance> {
        let occurs = |x| {
            literals
                .iter()
                .any(|l| contains(&l.l, x) || contains(&l.r, x))
        };
        self.blocks
            .iter()
            .enumerate()
            .filter(|(_, vars)| vars.iter().any(|(_, x)| occurs(x)))
            .map(|(block, vars)| {
                let values = vars
                    .iter()
                    .map(|(_, x)| DomainConstant::Terminal(x.clone()));
                (block, values.collect())
            })
            .collect()
    }

    /// Record the values of the existential quantifiers of the goal as witnesses, from the instances used by the proof
    /// and the clauses of the axioms and the negated goal. The proof may have used more instances than it needs, so
    /// every instance without which the goal is easily proven again is left out.
    fn values(&mut self, clauses: &[Clause], instances: Vec<Instance>) {
        let mut instances = self.unify_instances(instances);
        // the variables that are left have any value
        let any = self.symbol("any".to_string());
        let mut any_value = Substitution::default();
        for x in self.variables_of(&instances) {
            any_value.insert(x, DomainConstant::Terminal(any.clone()));
        }
        instances = map_instances(&instances, |t| subst(t, &any_value));

        // the largest values first
        let weight = |(_, values): &Instance| Reverse(values.iter().map(size).sum::<usize>());
        let steps = WITNESS_STEPS / instances.len().max(1);
        for instance in instances.iter().cloned().sorted_by_key(weight) {
            if instances.len() > 1 && steps >= MIN_WITNESS_STEPS {
                let mut others = instances.clone();
                others.retain(|other| *other != instance);
                if self.suffices(clauses, &others, steps) {
                    instances = others;
                }
            }
        }

        let wildcard = NamedSymbol {
            name: Rc::new("_".to_string()),
            id: any.id,
        };
        let wildcard = Substitution::from_iter([(any, DomainConstant::Terminal(wildcard))]);
        let instances = map_instances(&instances, |t| subst(t, &wildcard));
        for (block, vars) in self.blocks.iter().enumerate() {
            let alternatives: Vec<_> = instances
                .iter()
                .filter(|(b, _)| *b == block)
                .map(|(_, values)| values.clone())
                .collect();
            if !alternatives.is_empty() {
                let vars = vars.iter().map(|(v, _)| v.clone()).collect();
                self.witnesses.push(Witness::Values(vars, alternatives));
            }
        }
    }

    /// What the proof assumes of the Skolem functions in the values of the witnesses, from the clauses of the axioms and
    /// the negated goal: the shortest clauses with the function, or the variable it replaces if there are none
    fn facts(&self, clauses: &[Clause]) -> Vec<String> {
        let skolems = |terms: &mut dyn Iterator<Item = &DomainConstant>| -> Vec<NamedSymbol> {
            let mut subterms = Vec::new();
            for t in terms {
                positions(t, &mut vec![], &mut subterms);
            }
            subterms
                .into_iter()
                .map(|(_, t)| functor(t).0)
                .filter(|f| self.skolems.contains_key(f))
                .unique()
                .collect()
        };
        // the clauses of the witnessed quantifiers are what the proof refutes, and definitions have no meaning in the goal
        let clauses: Vec<_> = clauses
            .iter()
            .filter(|clause| {
                clause.instances.is_empty()
                    && clause.literals.iter().all(|l| {
                        let f = functor(&l.l).0;
                        !made_by_prover(&f) || self.skolems.contains_key(&f) || l.r != self.top
                    })
            })
            .map(|clause| {
                let mut terms = clause.literals.iter().flat_map(|l| [&l.l, &l.r]);
                (clause, skolems(&mut terms))
            })
            .collect();

        let mut explained = skolems(&mut self.witnesses.iter().flat_map(|w| {
            match w {
                Witness::Atoms(_) => [].iter(),
                Witness::Values(_, alternatives) => alternatives.as_slice().iter(),
            }
            .flatten()
        }));
        let mut facts = Vec::new();
        let mut i = 0;
        while let Some(f) = explained.get(i).cloned() {
            i += 1;
            let shortest = clauses
                .iter()
                .filter(|(_, skolems)| skolems.contains(&f))
                .min_set_by_key(|(clause, _)| clause.literals.len());
            if shortest.is_empty() {
                facts.push(format!("{f} stands for {}", self.skolems[&f]));
            }
            for (clause, skolems) in shortest {
                facts.push(self.display(clause));
                // the clause may mention Skolem functions that are not in the values
                for other in skolems {
                    if !explained.contains(other) {
                        explained.push(other.clone());
                    }
                }
            }
        }
        facts.into_iter().unique().collect()
    }

    /// Unify the instances of the same block: a proof may use `x = A` and `y = B` in different clauses
    fn unify_instances(&self, mut instances: Vec<Instance>) -> Vec<Instance> {
        let vars = self.variables_of(&instances);
        let unifier = |(a, xs): &Instance, (b, ys): &Instance| {
            let mut sigma = Substitution::default();
            (a == b
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| unify(x, y, &vars, &mut sigma)))
            .then_some(sigma)
        };
        while let Some(sigma) = instances
            .iter()
            .array_combinations()
            .find_map(|[a, b]| unifier(a, b))
        {
            // this makes at least two instances equal
            instances = map_instances(&instances, |t| resolve(t, &sigma));
        }
        instances
    }

    /// The variables in the values of instances
    fn variables_of(&self, instances: &[Instance]) -> Vec<NamedSymbol> {
        let mut subterms = Vec::new();
        for t in instances.iter().flat_map(|(_, values)| values) {
            positions(t, &mut vec![], &mut subterms);
        }
        subterms
            .into_iter()
            .filter_map(|(_, t)| match t {
                DomainConstant::Terminal(v) if self.variables.contains(v) => Some(v.clone()),
                _ => None,
            })
            .unique()
            .collect()
    }

    /// Whether the clauses are refuted within a number of steps, with only these instances of the existential
    /// quantifiers of the goal
    fn suffices(&mut self, clauses: &[Clause], instances: &[Instance], steps: usize) -> bool {
        self.clauses.clear();
        self.memory = 0;
        for clause in clauses {
            let choices = clause.instances.iter().map(|(block, vars)| {
                instances
                    .iter()
                    .filter(move |(b, _)| b == block)
                    .map(move |(_, values)| (vars, values))
            });
            // the product of no blocks is a single empty choice: the clause itself
            for choice in choices.multi_cartesian_product() {
                let theta: Substitution = choice
                    .into_iter()
                    .flat_map(|(vars, values)| vars.iter().zip(values))
                    .map(|(x, value)| (functor(x).0, value.clone()))
                    .collect();
                let literals = clause
                    .literals
                    .iter()
                    .map(|l| Literal {
                        positive: l.positive,
                        l: subst(&l.l, &theta),
                        r: subst(&l.r, &theta),
                    })
                    .collect();
                self.add(literals, clause.origin, vec![], vec![]);
            }
        }
        matches!(self.saturate(steps), Ok(Outcome::Proven(..)))
    }

    /// The atom naming a BDD node, adding its definition
    #[allow(clippy::mutable_key_type)]
    fn definition(
        &mut self,
        bdd: &BDD<NamedSymbol>,
        scope: &Scope,
        names: &mut FxHashMap<BDD<NamedSymbol>, SymbolicBDD>,
    ) -> io::Result<SymbolicBDD> {
        let Node::Choice(hi, v, lo) = bdd.node() else {
            return Ok(if bdd.is_true() {
                SymbolicBDD::True
            } else {
                SymbolicBDD::False
            });
        };
        if let Some(name) = names.get(bdd) {
            return Ok(name.clone());
        }
        let hi = self.definition(&hi, scope, names)?;
        let lo = self.definition(&lo, scope, names)?;
        let var = SymbolicBDD::from_term(&self.atom(&v));
        let symbol = self.symbol(format!("def{}", self.fresh + 1));
        let name = SymbolicBDD::from_term(&application(&symbol, scope.universals.clone()));
        let ite = SymbolicBDD::Ite(Box::new(var), Box::new(hi), Box::new(lo));
        let clauses = self.nnf(
            &SymbolicBDD::binop(BinaryOperator::Iff, name.clone(), ite),
            true,
            scope,
        )?;
        self.definitions.extend(clauses);
        names.insert(bdd.clone(), name.clone());
        Ok(name)
    }

    /// Whether a formula applies a predicate defined by rules to a term with a variable or Skolem function of the proof
    /// (a symbol made by [Self::symbol]), which the rewriter would match syntactically
    fn applies_rule_to_variable(&self, f: &SymbolicBDD, scope: &Scope) -> bool {
        match f {
            SymbolicBDD::RuleApplication(t) => {
                let t = subst(t, &scope.terms);
                let mut subterms = Vec::new();
                positions(&t, &mut vec![], &mut subterms);
                self.rewriter.defines(&t)
                    && subterms.iter().any(|(_, t)| made_by_prover(&functor(t).0))
            }
            other => other
                .children()
                .into_iter()
                .any(|c| self.applies_rule_to_variable(c, scope)),
        }
    }

    /// The clauses of a conjunction or disjunction of clauses. Before distributing a disjunction over large
    /// conjunctions, the larger side is named by a new atom `def(..)` over its variables, which implies it
    /// (Plaisted & Greenbaum, 1986).
    fn combine(
        &mut self,
        conjunction: bool,
        a: Vec<Vec<Literal>>,
        b: Vec<Vec<Literal>>,
    ) -> Vec<Vec<Literal>> {
        if conjunction {
            return [a, b].concat();
        }
        let (mut a, mut b) = (a, b);
        if a.len() > 1 && b.len() > 1 && a.len() * b.len() > DISTRIBUTION_LIMIT {
            if a.len() < b.len() {
                std::mem::swap(&mut a, &mut b);
            }
            let vars: Vec<_> = a
                .iter()
                .flatten()
                .flat_map(|l| [&l.l, &l.r])
                .flat_map(|t| {
                    let mut subterms = Vec::new();
                    positions(t, &mut vec![], &mut subterms);
                    subterms
                        .into_iter()
                        .map(|(_, t)| t.clone())
                        .collect::<Vec<_>>()
                })
                .filter(|t| matches!(t, DomainConstant::Terminal(v) if self.variables.contains(v)))
                .unique()
                .collect();
            let symbol = self.symbol(format!("def{}", self.fresh + 1));
            let atom = if vars.is_empty() {
                DomainConstant::Terminal(symbol)
            } else {
                DomainConstant::Application(symbol, vars)
            };
            let negative = Literal {
                positive: false,
                l: atom.clone(),
                r: self.top.clone(),
            };
            for clause in a {
                self.definitions
                    .push([vec![negative.clone()], clause].concat());
            }
            a = vec![vec![Literal {
                positive: true,
                l: atom,
                r: self.top.clone(),
            }]];
        }
        a.iter()
            .cartesian_product(&b)
            .map(|(x, y)| [x.clone(), y.clone()].concat())
            .collect()
    }

    fn symbol(&mut self, name: String) -> NamedSymbol {
        self.fresh += 1;
        NamedSymbol {
            name: Rc::new(name),
            id: usize::MAX / 2 + self.fresh,
        }
    }

    /// Add a clause with fresh variables, returning its index
    fn add(
        &mut self,
        literals: Vec<Literal>,
        origin: &'static str,
        parents: Vec<usize>,
        instances: Vec<Instance>,
    ) -> usize {
        let mut theta = Substitution::default();
        let mut vars = Vec::new();
        let mut subterms = Vec::new();
        for literal in &literals {
            positions(&literal.l, &mut vec![], &mut subterms);
            positions(&literal.r, &mut vec![], &mut subterms);
        }
        for (_, t) in subterms {
            if let DomainConstant::Terminal(v) = t
                && self.variables.contains(v)
                && !theta.contains_key(v)
            {
                let fresh = self.symbol(v.name.to_string());
                self.variables.insert(fresh.clone());
                vars.push(fresh.clone());
                theta.insert(v.clone(), DomainConstant::Terminal(fresh));
            }
        }
        let literals = literals
            .iter()
            .filter(|l| l.positive || l.l != l.r)
            .map(|l| Literal {
                positive: l.positive,
                l: subst(&l.l, &theta),
                r: subst(&l.r, &theta),
            })
            .collect();
        let instances = map_instances(&instances, |t| subst(t, &theta));
        self.memory += instances
            .iter()
            .flat_map(|(_, values)| values)
            .map(|t| size(t) * size_of::<DomainConstant>())
            .sum::<usize>();
        self.clauses.push(Clause {
            literals,
            vars,
            origin,
            parents,
            instances,
        });
        let c = self.clauses.len() - 1;
        self.memory += size_of::<Clause>()
            + self.clauses[c].literals.len() * size_of::<Literal>()
            + self.weight(c) * size_of::<DomainConstant>();
        c
    }

    /// The outcome for the empty clause `c`. The rules are contradictory if it does not depend on the goal.
    fn proven(&mut self, c: usize) -> io::Result<Outcome> {
        let derivation = self.derivation(c);
        if derivation.iter().all(|&c| self.clauses[c].origin != GOAL) {
            return Err(invalid(
                "the rewrite rules contradict each other, so every formula would be a theorem",
            ));
        }
        self.used.clone_from(&self.clauses[c].instances);
        Ok(Outcome::Proven(
            self.proof(derivation),
            Vec::new(),
            Vec::new(),
        ))
    }

    fn saturate(&mut self, steps: usize) -> io::Result<Outcome> {
        let mut by_weight = BinaryHeap::new();
        let mut by_age = BinaryHeap::new();
        let mut taken = FxHashSet::default();
        let mut passive: Vec<usize> = (0..self.clauses.len()).collect();
        let mut active: Vec<usize> = Vec::new();
        let mut demodulators: Vec<(Rule, usize)> = Vec::new();

        let memory_limit = self.finite.env.memory_limit();
        for step in 0..steps {
            // a step does not reach the check below if its clause is redundant
            if is_expired(self.deadline) {
                return Ok(Outcome::Unknown);
            }
            for c in std::mem::take(&mut passive) {
                by_weight.push(Reverse((self.weight(c), c)));
                by_age.push(Reverse(c));
            }
            let next = |taken: &FxHashSet<usize>,
                        by_weight: &mut BinaryHeap<_>,
                        by_age: &mut BinaryHeap<_>| loop {
                let c = if step % 5 == 0 {
                    by_age.pop().map(|Reverse(c)| c)
                } else {
                    by_weight.pop().map(|Reverse((_, c))| c)
                }?;
                if !taken.contains(&c) {
                    return Some(c);
                }
            };
            let Some(given) = next(&taken, &mut by_weight, &mut by_age) else {
                return Ok(Outcome::Disproven(None));
            };
            taken.insert(given);
            let Some(given) = self.simplify(given, &active, &demodulators) else {
                continue;
            };
            if self.clauses[given].literals.is_empty() {
                return self.proven(given);
            }

            active.retain(|&a| !self.subsumes(given, a));
            if let Some(rule) = self.demodulator(given) {
                demodulators.push((rule, given));
            }
            active.push(given);

            let copy = self.rename(given);
            for &other in &active {
                if is_expired(self.deadline) || self.memory > memory_limit {
                    return Ok(Outcome::Unknown);
                }
                let other = if other == given { copy } else { other };
                for (a, b) in [(given, other), (other, given)] {
                    for conclusion in self.superpose(a, b) {
                        passive.push(conclusion);
                    }
                }
            }
            for conclusion in self.resolve_and_factor(given) {
                passive.push(conclusion);
            }
            if let Some(&empty) = passive
                .iter()
                .find(|&&c| self.clauses[c].literals.is_empty())
            {
                return self.proven(empty);
            }
        }
        Ok(Outcome::Unknown)
    }

    fn weight(&self, c: usize) -> usize {
        self.clauses[c]
            .literals
            .iter()
            .map(|l| size(&l.l) + size(&l.r))
            .sum()
    }

    fn rename(&mut self, c: usize) -> usize {
        let literals = self.clauses[c].literals.clone();
        let origin = self.clauses[c].origin;
        let parents = self.clauses[c].parents.clone();
        let instances = self.clauses[c].instances.clone();
        self.add(literals, origin, parents, instances)
    }

    /// Simplify a clause by demodulation, removing `s != s` and duplicate literals, and delete it if it is a tautology
    /// or subsumed by an active clause
    fn simplify(
        &mut self,
        c: usize,
        active: &[usize],
        demodulators: &[(Rule, usize)],
    ) -> Option<usize> {
        let mut literals: Vec<Literal> = Vec::new();
        let mut used = Vec::new();
        let mut instances = self.clauses[c].instances.clone();
        let mut changed = false;
        for literal in &self.clauses[c].literals {
            let atom = self.is_atom(literal);
            let l = self.demodulate(&literal.l, atom, demodulators, &mut used, &mut instances);
            let r = self.demodulate(&literal.r, false, demodulators, &mut used, &mut instances);
            changed |= l != literal.l || r != literal.r;
            let simplified = Literal {
                positive: literal.positive,
                l,
                r,
            };
            if !simplified.positive && simplified.l == simplified.r {
                changed = true;
                continue;
            }
            if simplified.positive && simplified.l == simplified.r {
                return None;
            }
            if literals
                .iter()
                .any(|o| same_atom(o, &simplified) && o.positive != simplified.positive)
            {
                return None;
            }
            if literals
                .iter()
                .any(|o| same_atom(o, &simplified) && o.positive == simplified.positive)
            {
                changed = true;
                continue;
            }
            literals.push(simplified);
        }
        let c = if changed {
            self.add(
                literals,
                "simplification",
                [vec![c], used].concat(),
                instances,
            )
        } else {
            c
        };
        (!active.iter().any(|&a| self.subsumes(a, c))).then_some(c)
    }

    /// Rewrite a term, or the atom of a predicate, to normal form with the demodulators, collecting the clauses of the
    /// demodulators that were used and their instances of the goal. A demodulator `p(..) -> true` only rewrites an atom.
    fn demodulate(
        &self,
        t: &DomainConstant,
        atom: bool,
        demodulators: &[(Rule, usize)],
        used: &mut Vec<usize>,
        instances: &mut Vec<Instance>,
    ) -> DomainConstant {
        let mut t = t.clone();
        'rewrite: loop {
            for (rule, clause) in demodulators {
                let s = if rule.rhs != SymbolicBDD::from_term(&self.top) {
                    // a term which grows too large is not simplified, as deleting its clause would be unsound
                    let Ok(s) = normalize(&t, std::slice::from_ref(rule)) else {
                        continue;
                    };
                    s
                } else if atom
                    && match_pattern(&rule.lhs, &t, &rule.vars, &mut Substitution::default())
                {
                    self.top.clone()
                } else {
                    continue;
                };
                if s != t {
                    let goal = &self.clauses[*clause].instances;
                    if !goal.is_empty() {
                        let mut matches = Vec::new();
                        rewrite_steps(&t, rule, &mut matches);
                        for sigma in matches {
                            instances.extend(map_instances(goal, |t| subst(t, &sigma)));
                        }
                    }
                    t = s;
                    if !used.contains(clause) {
                        used.push(*clause);
                    }
                    continue 'rewrite;
                }
            }
            return t;
        }
    }

    /// An oriented unit equation of a clause as a rewrite rule
    fn demodulator(&self, c: usize) -> Option<Rule> {
        let clause = &self.clauses[c];
        let [literal] = clause.literals.as_slice() else {
            return None;
        };
        if !literal.positive {
            return None;
        }
        [(&literal.l, &literal.r), (&literal.r, &literal.l)]
            .into_iter()
            .find(|(l, r)| lpo(l, r, &clause.vars, &self.precedence))
            .map(|(l, r)| Rule {
                vars: clause.vars.clone(),
                lhs: l.clone(),
                rhs: SymbolicBDD::from_term(r),
            })
    }

    /// Whether an instance of the literals of clause `a` is contained in the literals of clause `b`, as multisets
    fn subsumes(&self, a: usize, b: usize) -> bool {
        fn extend(
            top: &DomainConstant,
            pattern: &[Literal],
            target: &[Literal],
            used: &mut Vec<usize>,
            vars: &[NamedSymbol],
            sigma: &Substitution,
        ) -> bool {
            let Some((first, rest)) = pattern.split_first() else {
                return true;
            };
            (0..target.len()).any(|k| {
                let t = &target[k];
                !used.contains(&k)
                    && t.positive == first.positive
                    && (t.r == *top) == (first.r == *top)
                    && [(&first.l, &first.r), (&first.r, &first.l)]
                        .into_iter()
                        .any(|(l, r)| {
                            let mut sigma = sigma.clone();
                            used.push(k);
                            let found = match_pattern(l, &t.l, vars, &mut sigma)
                                && match_pattern(r, &t.r, vars, &mut sigma)
                                && extend(top, rest, target, used, vars, &sigma);
                            used.pop();
                            found
                        })
            })
        }
        let (a, b) = (&self.clauses[a], &self.clauses[b]);
        a.literals.len() <= b.literals.len()
            && extend(
                &self.top,
                &a.literals,
                &b.literals,
                &mut Vec::new(),
                &a.vars,
                &Substitution::default(),
            )
    }

    /// Whether inferences may use a literal of a clause: the heaviest negative literal is selected if there is one,
    /// otherwise the literals that may be maximal (no other literal is greater)
    fn eligible(&self, c: usize, i: usize) -> bool {
        let clause = &self.clauses[c];
        let selected = clause
            .literals
            .iter()
            .enumerate()
            .filter(|(_, l)| !l.positive)
            .max_by_key(|(k, l)| (size(&l.l) + size(&l.r), Reverse(*k)))
            .map(|(k, _)| k);
        if let Some(selected) = selected {
            return i == selected;
        }
        let greater = |a: &Literal, b: &Literal| {
            [&a.l, &a.r].into_iter().any(|s| {
                [&b.l, &b.r].into_iter().all(|t| {
                    lpo(s, t, &clause.vars, &self.precedence)
                        || (s == t && !a.positive && b.positive)
                })
            })
        };
        let literal = &clause.literals[i];
        !clause
            .literals
            .iter()
            .enumerate()
            .any(|(j, other)| j != i && greater(other, literal))
    }

    /// Superposition of a positive equation of clause `from` into a literal of clause `into`
    fn superpose(&mut self, from: usize, into: usize) -> Vec<usize> {
        let vars = [
            self.clauses[from].vars.clone(),
            self.clauses[into].vars.clone(),
        ]
        .concat();
        let greater = |s: &DomainConstant, t: &DomainConstant| lpo(s, t, &vars, &self.precedence);
        let mut conclusions = Vec::new();
        for (i, equation) in self.clauses[from].literals.iter().enumerate() {
            if !equation.positive || !self.eligible(from, i) {
                continue;
            }
            for (s, t) in [(&equation.l, &equation.r), (&equation.r, &equation.l)] {
                if greater(t, s) || *s == self.top {
                    continue;
                }
                for (j, target) in self.clauses[into].literals.iter().enumerate() {
                    if !self.eligible(into, j) {
                        continue;
                    }
                    for (w, other, left) in
                        [(&target.l, &target.r, true), (&target.r, &target.l, false)]
                    {
                        if greater(other, w) {
                            continue;
                        }
                        let mut subterms = Vec::new();
                        positions(w, &mut vec![], &mut subterms);
                        for (path, u) in subterms {
                            let predicate = path.is_empty() && *other == self.top;
                            if matches!(u, DomainConstant::Terminal(v) if vars.contains(v))
                                || *u == self.top
                                || (*t == self.top && !predicate)
                                || (predicate
                                    && matches!(s, DomainConstant::Terminal(v) if vars.contains(v)))
                            {
                                continue;
                            }
                            let mut sigma = Substitution::default();
                            if !unify(s, u, &vars, &mut sigma)
                                || greater(&resolve(t, &sigma), &resolve(s, &sigma))
                                || greater(&resolve(other, &sigma), &resolve(w, &sigma))
                            {
                                continue;
                            }
                            let rewritten = replace(w, &path, t);
                            let (l, r) = if left {
                                (rewritten, other.clone())
                            } else {
                                (other.clone(), rewritten)
                            };
                            let mut literals: Vec<Literal> = self.clauses[from]
                                .literals
                                .iter()
                                .enumerate()
                                .filter(|(k, _)| *k != i)
                                .chain(
                                    self.clauses[into]
                                        .literals
                                        .iter()
                                        .enumerate()
                                        .filter(|(k, _)| *k != j),
                                )
                                .map(|(_, l)| l.clone())
                                .collect();
                            literals.push(Literal {
                                positive: target.positive,
                                l,
                                r,
                            });
                            let instances = [from, into].map(|c| {
                                map_instances(&self.clauses[c].instances, |t| resolve(t, &sigma))
                            });
                            conclusions.push((
                                instantiate(&literals, &sigma),
                                [from, into],
                                instances.concat(),
                            ));
                        }
                    }
                }
            }
        }
        conclusions
            .into_iter()
            .map(|(literals, parents, instances)| {
                self.add(literals, "superposition", parents.to_vec(), instances)
            })
            .collect()
    }

    /// Equality resolution and equality factoring of a clause
    fn resolve_and_factor(&mut self, c: usize) -> Vec<usize> {
        let clause = &self.clauses[c];
        let vars = &clause.vars;
        let without = |skip: usize| -> Vec<Literal> {
            clause
                .literals
                .iter()
                .enumerate()
                .filter(|(k, _)| *k != skip)
                .map(|(_, l)| l.clone())
                .collect()
        };
        let instances =
            |sigma: &Substitution| map_instances(&clause.instances, |t| resolve(t, sigma));
        let mut conclusions = Vec::new();
        for (i, a) in clause.literals.iter().enumerate() {
            if !self.eligible(c, i) {
                continue;
            }
            let mut sigma = Substitution::default();
            if !a.positive && unify(&a.l, &a.r, vars, &mut sigma) {
                conclusions.push((
                    instantiate(&without(i), &sigma),
                    "equality resolution",
                    instances(&sigma),
                ));
            }
            if !a.positive {
                continue;
            }
            for (j, b) in clause.literals.iter().enumerate() {
                if j == i || !b.positive || self.is_atom(a) != self.is_atom(b) {
                    continue;
                }
                for (s, t) in [(&a.l, &a.r), (&a.r, &a.l)] {
                    for (s2, t2) in [(&b.l, &b.r), (&b.r, &b.l)] {
                        let mut sigma = Substitution::default();
                        if unify(s, s2, vars, &mut sigma)
                            && !lpo(
                                &resolve(t, &sigma),
                                &resolve(s, &sigma),
                                vars,
                                &self.precedence,
                            )
                        {
                            let mut literals = without(i);
                            literals.push(Literal {
                                positive: false,
                                l: t.clone(),
                                r: t2.clone(),
                            });
                            conclusions.push((
                                instantiate(&literals, &sigma),
                                "equality factoring",
                                instances(&sigma),
                            ));
                        }
                    }
                }
            }
        }
        conclusions
            .into_iter()
            .map(|(literals, origin, instances)| self.add(literals, origin, vec![c], instances))
            .collect()
    }

    /// A clause with all clauses it was derived from
    fn derivation(&self, c: usize) -> FxHashSet<usize> {
        let mut used = FxHashSet::default();
        let mut stack = vec![c];
        while let Some(c) = stack.pop() {
            if used.insert(c) {
                stack.extend(&self.clauses[c].parents);
            }
        }
        used
    }

    /// A derivation, one line per clause
    fn proof(&self, derivation: FxHashSet<usize>) -> Vec<String> {
        derivation
            .into_iter()
            .sorted()
            .map(|c| {
                let clause = &self.clauses[c];
                let parents = if clause.parents.is_empty() {
                    String::new()
                } else {
                    format!(" {}", clause.parents.iter().join(", "))
                };
                format!("{c}. {} [{}{parents}]", self.display(clause), clause.origin)
            })
            .collect()
    }

    /// A clause in rsbdd syntax, with distinct names for its variables
    fn display(&self, clause: &Clause) -> String {
        if clause.literals.is_empty() {
            return "false".to_string();
        }
        let mut names = FxHashSet::default();
        let theta: Substitution = clause
            .vars
            .iter()
            .map(|v| {
                let name = (0..)
                    .map(|i| {
                        if i == 0 {
                            v.name.to_string()
                        } else {
                            format!("{}{i}", v.name)
                        }
                    })
                    .find(|n| names.insert(n.clone()))
                    .expect("unbounded names");
                let renamed = NamedSymbol {
                    name: Rc::new(name),
                    id: v.id,
                };
                (v.clone(), DomainConstant::Terminal(renamed))
            })
            .collect();
        clause
            .literals
            .iter()
            .map(|literal| {
                let sign = if literal.positive { "" } else { "-" };
                let l = subst(&literal.l, &theta);
                if literal.r == self.top {
                    format!("{sign}{l}")
                } else {
                    format!("{sign}({l} = {})", subst(&literal.r, &theta))
                }
            })
            .join(" | ")
    }
}

/// Whether a symbol is a variable, Skolem function or definition made by [Prover::symbol], or `true`
pub(crate) const fn made_by_prover(symbol: &NamedSymbol) -> bool {
    symbol.id >= usize::MAX / 2
}

fn application(f: &NamedSymbol, args: Vec<DomainConstant>) -> DomainConstant {
    if args.is_empty() {
        DomainConstant::Terminal(f.clone())
    } else {
        DomainConstant::Application(f.clone(), args)
    }
}

/// Collect the symbols of the terms of the equations in a formula
fn equated(f: &SymbolicBDD, symbols: &mut FxHashSet<NamedSymbol>) {
    if let SymbolicBDD::BinaryOp(BinaryOperator::Equals, l, r) = f {
        for operand in [l, r] {
            if let Ok(t) = term(operand, &Substitution::default()) {
                let mut subterms = Vec::new();
                positions(&t, &mut vec![], &mut subterms);
                symbols.extend(subterms.into_iter().map(|(_, t)| functor(t).0));
            }
        }
    }
    for c in f.children() {
        equated(c, symbols);
    }
}

fn functor(t: &DomainConstant) -> (NamedSymbol, usize) {
    match t {
        DomainConstant::Terminal(c) => (c.clone(), 0),
        DomainConstant::Application(f, args) => (f.clone(), args.len()),
    }
}

/// Apply a function to the values of instances, leaving out duplicates
fn map_instances(
    instances: &[Instance],
    f: impl Fn(&DomainConstant) -> DomainConstant,
) -> Vec<Instance> {
    let mut mapped: Vec<Instance> = Vec::with_capacity(instances.len());
    for (block, values) in instances {
        let instance = (*block, values.iter().map(&f).collect());
        if !mapped.contains(&instance) {
            mapped.push(instance);
        }
    }
    mapped
}

/// Rewrite a term to normal form with a rule as [normalize] does, collecting the match of every step
fn rewrite_steps(
    t: &DomainConstant,
    rule: &Rule,
    matches: &mut Vec<Substitution>,
) -> DomainConstant {
    let mut t = match t {
        DomainConstant::Terminal(_) => t.clone(),
        DomainConstant::Application(f, args) => {
            let args = args.iter().map(|a| rewrite_steps(a, rule, matches));
            DomainConstant::Application(f.clone(), args.collect())
        }
    };
    let mut sigma = Substitution::default();
    if match_pattern(&rule.lhs, &t, &rule.vars, &mut sigma)
        && let Ok(rhs) = term(&rule.rhs, &sigma)
    {
        matches.push(sigma);
        t = rewrite_steps(&rhs, rule, matches);
    }
    t
}

fn same_atom(a: &Literal, b: &Literal) -> bool {
    (a.l == b.l && a.r == b.r) || (a.l == b.r && a.r == b.l)
}

fn instantiate(literals: &[Literal], sigma: &Substitution) -> Vec<Literal> {
    literals
        .iter()
        .map(|l| Literal {
            positive: l.positive,
            l: resolve(&l.l, sigma),
            r: resolve(&l.r, sigma),
        })
        .collect()
}
