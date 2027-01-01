# Theorem proving

This chapter builds on [Rewrite rules](rewriting.md).

## Theorem proving by term rewriting

A symbol used inside a term or as an operand of `=` is a function symbol. Its rules are term rules: the right-hand
side is a term instead of a formula.

```
sum y # plus(_0, y) -> y;
sum x, y # plus(suc(x), y) -> suc(plus(x, y));

plus(suc(_0), suc(_0)) = suc(suc(_0))
```

- Terms are rewritten to normal form (innermost first, using the first matching rule) before they are compared,
  matched against rules or turned into boolean variables. `t1 = t2` therefore holds modulo the term rules, and
  `p(plus(_0, A))` and `p(A)` are the same proposition.
- If the term rules form a convergent (terminating and confluent) rewrite system, two terms are equal in the
  equational theory of the rules if and only if their normal forms are identical (Knuth & Bendix, 1970; Baader &
  Nipkow, *Term Rewriting and All That*, 1998). A theorem is proven if the formula evaluates to `true`.
- The rules are [completed](#completion) if possible. Otherwise convergence is not checked: a system
  that does not seem to terminate is an error, and the result of a non-confluent system depends on the order of the rules.
- Quantifiers range over the normal forms of the ground terms in the formula and an arbitrary constant. The theorem
  `forall x # plus(x, _0) = x` is therefore not proven by rewriting, as `plus(x', _0)` cannot be rewritten. Use
  `induct` for a proof for all values.

See [examples/peano_arith.txt](../examples/peano_arith.txt) and [examples/group.txt](../examples/group.txt), which proves
theorems of group theory from the group axioms by [completion](#completion).

Term rules combine with unknowns solved by the solver. [examples/peano_solve.txt](../examples/peano_solve.txt) finds
natural numbers `x` and `y` with `x + y = 4` and `x * y = 3`, and proves by refutation that `x` is odd in every
solution: adding the negation of the theorem makes the formula unsatisfiable.

```bash
rsbdd examples/peano_solve.txt -t -ft
```

The BDD, obtained with `rsbdd examples/peano_solve.txt -c true -d peano_solve.dot`, has two paths to `true`:
`x = 1, y = 3` and `x = 3, y = 1`. The `-c true` flag omits every value that occurs in no solution.

![peano solve bdd](images/peano_solve_bdd.svg)

## Completion

Term rules need not form a convergent rewrite system: they are completed by Knuth-Bendix completion (Knuth & Bendix,
1970), which adds the equations needed for confluence (critical pairs) as new rules. The three group axioms below do
not rewrite `mul(x, e)`, but completion derives the convergent rewrite system of Knuth and Bendix, with rules such as
`mul(x, e) -> x` and `inv(inv(x)) -> x`, which prove both goals.

```
sum x # mul(e, x) -> x;
sum x # mul(inv(x), x) -> e;
sum x, y, z # mul(mul(x, y), z) -> mul(x, mul(y, z));

mul(x, e) = x;
mul(x, inv(x)) = e
```

- The given rules keep their direction. Derived equations are oriented by the lexicographic path order, with the
  default precedence of Prover9: constants are the smallest symbols, followed by symbols of increasing arity, with
  unary symbols the largest. Symbols of the same arity are ordered by their first occurrence.
- A name in a goal that does not occur in the rules, such as `x` above, is an arbitrary constant: the goal is proven
  for every value of `x`, like the Skolem constant Prover9 introduces when denying the goal.
- A completed rule set has equational semantics: with `f(a) -> b; f(a) -> c`, both `f(a) = b` and `f(a) = c` hold.
- If completion fails, because a derived equation cannot be oriented or completion does not finish within 1000 steps,
  the rules are used as given. A given rule that does not terminate, such as `f(x, y) -> f(y, x)`, is then an
  error: rewriting stops when a term takes too many steps or grows too large.

See [examples/right_identity.txt](../examples/right_identity.txt), the same problem as
[examples/in_progress/right-identity.prover9.txt](../examples/in_progress/right-identity.prover9.txt) for Prover9.

## Proofs by induction

Rewriting proves `plus(suc(_0), _0) = suc(_0)`, but not `plus(x, _0) = x` for every natural number `x`: `plus`
recurses on its first argument, so `plus(x, _0)` cannot be rewritten while `x` is unknown. `induct` proves such an
equation by structural induction.

```
sum y # plus(_0, y) -> y;
sum x, y # plus(suc(x), y) -> suc(plus(x, y));

induct x # plus(x, _0) = x;
induct x, y # plus(x, suc(y)) = suc(plus(x, y));
induct x, y # plus(x, y) = plus(y, x)
```

- `induct x, y # l = r` proves the equation `l = r` by induction on `x`, for every value of `y`.
- The cases are the patterns of the rules of the function applied to `x` (a cover set): `_0` and `suc(x')` for
  `plus`. A case is proven if both sides rewrite to the same normal form. The induction hypothesis for every variable
  of the pattern, such as `plus(x', _0) = x'`, is used as an extra rewrite rule in that case.
- If the sides of a case have different normal forms, the case is generalised into a lemma: the variables and
  Skolem constants such as `x'` become variables. The lemma is proven by induction on one of its variables, using
  the definitions and proven lemmas but not the induction hypotheses, and becomes a rewrite rule. Lemmas are
  speculated up to two levels deep. Commutativity of `plus` is proven without stating any lemma: its cases need
  `plus(y, _0) = y` and `plus(y, suc(x)) = suc(plus(y, x))`, which are discovered.
- A proven equation `l = r` becomes the rewrite rule `l -> r` (or `r -> l` if `l` is a variable) for the remainder of
  the formula, so it can be used as a lemma. An equation such as commutativity, which would rewrite forever, is not
  added. In the example above, the first two theorems are also discovered as lemmas if they are not stated.
- `induct` is `true` if the equation is proven, and `false` if it is not. As the method is incomplete, `false` means
  "not proven" rather than "disproven", so `induct` should not be negated.

This follows the Boyer–Moore approach (Boyer & Moore, *A Computational Logic*, 1979): the induction scheme follows the
recursion of the definitions (cover set induction; Zhang, Kapur & Krishnamoorthy, 1988), the hypothesis is used by
rewriting (rewriting induction; Reddy, 1990), and proven theorems become rewrite rules.

Limitations:
- Only lemmas that generalise a stuck case are discovered. A lemma that cannot be oriented, such as a permutative
  lemma `plus(x, plus(y, z)) = plus(y, plus(x, z))`, cannot be used as a rewrite rule, so commutativity of `times`
  is not proven.
- The body of `induct` must be a single equation.
- The patterns of the rules are assumed to cover all values (sufficient completeness): the theorem is proven for the
  terms covered by the rules, i.e. `_0` and `suc(..)`.
- Induction variables must not be used as constants in the rules.

See [examples/induction.txt](../examples/induction.txt), which proves identity, commutativity and associativity of
addition.

## First-order proofs

The solver decides formulas over the ground terms in the formula (and an arbitrary constant for every quantified
variable), which is a finite model check. `rsbdd --prove` instead decides whether a formula is a theorem of
first-order logic with equality, over every domain. For example, `exists x, y # -(x = y)` holds over the terms in the
formula, but it is not a theorem, as a domain may have a single element.

```bash
rsbdd examples/fol/dreadbury.txt --prove
```

[examples/fol/dreadbury.txt](../examples/fol/dreadbury.txt) is Pelletier's problem 55 (TPTP PUZ001), *who killed Aunt
Agatha?*: the facts imply that Agatha killed herself. The output is the proof, ending in `theorem`:

```
0. lives(sk1) [negated goal]
1. killed(sk1, agatha) [negated goal]
...
136. (sk1 = agatha) [simplification 122, 63]
140. -killed(sk1, agatha) [superposition 136, 14]
161. false [simplification 140, 1]
theorem
```

- The rewrite rules are axioms, read as in finite mode: a term rule `l -> r` is the equation `l = r` for all values
  of its variables, and the rules of a predicate are its definition (Clark completion): an application holds if and
  only if some rule matches, and the right-hand side of every matching rule holds. The rest of the formula is the
  goal.
- Distinct names are distinct elements (unique names), unless an equation of the formula may equate them. See
  [Finite mode and first-order proofs](finite_and_first_order.md#unique-names).
- Names that are not bound by a quantifier are constants, so a goal holds for every value of them. Boolean variables
  are propositions, and a quantifier over a boolean variable ranges over `true` and `false`.
- The negated goal and the axioms are Skolemized and converted to clauses (with definitions for large subformulas;
  Plaisted & Greenbaum, 1986). The clauses are saturated by superposition (Bachmair & Ganzinger, 1994) in a
  given-clause loop: superposition, equality resolution and equality factoring, restricted by the lexicographic path
  order of [completion](#completion) and a selected negative literal. Clauses are simplified by demodulation with
  oriented unit equations, and deleted if they are tautologies or subsumed. A predicate `p(..)` is the equation
  `p(..) = true`.
- Every line of the proof is a clause with the rule that derived it and the clauses it was derived from;
  simplification also lists the unit equations it rewrote with.
- The result is `theorem` with the proof (exit status 10) if the empty clause is derived, `not a theorem` (20) if the
  clauses are saturated without it, and `unknown` (30) if no proof is found within 100000 given clauses. As
  first-order validity is undecidable, a formula that is not a theorem may also give `unknown`.
- With `--timeout <SECONDS>`, the result is also `unknown` if there is no answer after about that time. The first half
  is for the proof, and the rest for the countermodel below. `--memory-limit <MiB>` ends the search for a proof when
  the clauses use about that much memory.
- Rules that contradict each other, such as `p(A) -> -p(A)`, are an error, because every formula would be a theorem.
  The rules alone are searched for a contradiction for a limited number of steps after a proof, so a contradiction that
  is hard to find is not reported.
- Options for the output of the solver, such as `--truthtable` and `--model`, cannot be used with `--prove`.
- Without a proof, the BDD searches for a countermodel: a model of the clauses of the axioms and the negated goal over
  the domain `e1, .., en` for `n` from 1 up to 16, as Mace4 does (McCune, 2003). Every ground atom and every value of
  a function is a boolean variable, and a function has exactly one value for every argument. Every ground instance of
  a clause is a BDD constraint, flattened on the values of its nested terms: `m(m(x, y), z)` becomes `m(k, z)` under
  the assumption `m(x, y) = k`. The values are searched depth-first with unit propagation, choosing constants first,
  and with the least number heuristic: a value that no decision mentions yet is only tried for the smallest such
  element, as the others are interchangeable. The search stops at the first domain that needs more than a million BDD
  nodes or 100000 decisions. If there is a countermodel, the result is `not a theorem` with the domain, the atoms that
  are true or false in the model, and the values of the functions:

  ```bash
  rsbdd --prove -e '(exists y # p(y)) => (forall y # p(y))'
  ```
  ```
  domain: e1, e2
  p(e1)
  -p(e2)
  sk1 = e1
  sk2 = e2
  not a theorem
  ```

  The Skolem functions `sk..` are the witnesses of the negated goal; the definitions of the clauses are left out of
  the model. Examples: a symmetric and transitive relation that is not reflexive
  ([symmetric_transitive.txt](../examples/fol/symmetric_transitive.txt)), 'everybody loves somebody' without somebody
  loved by everybody ([quantifier_swap.txt](../examples/fol/quantifier_swap.txt)), a non-commutative monoid of three
  elements ([monoid.txt](../examples/fol/monoid.txt)), and the non-commutative group of six elements that Mace4 finds
  ([non_commutative_group.txt](../examples/fol/non_commutative_group.txt)).
  [hilbert_hotel.txt](../examples/fol/hilbert_hotel.txt) is not a theorem either, but only an infinite domain shows
  it, so the result has no countermodel.
- Counting, fixed points, atom quantifiers and atom substitution are evaluated as in finite mode, and an equation
  proven by `induct` becomes an axiom. With `--witness`, a proof also prints a witness of every atom quantifier that
  is existential in the goal and not inside a universal quantifier: the atoms that are true in a choice of its atoms,
  found by the BDD, that satisfies an `exists p(_) # f`, or falsifies a `forall p(_) # f` under a negation:

  ```bash
  rsbdd --prove --witness -e 'exists p(_) # p(A) & -p(B)'
  ```
  ```
  1. false [negated goal]
  witness: p(A)
  theorem
  ```

  For [sudoku.txt](../examples/fol/sudoku.txt), the witness is the solution of the sudoku.
- `--witness` also prints the values of the variables of every outermost `exists` of the goal that the proof uses:

  ```bash
  rsbdd --prove --witness -e 'p(A) & q(B) => exists x, y # p(x) & q(y)'
  ```
  ```
  1. p(A) [negated goal]
  2. q(B) [negated goal]
  3. -p(x) | -q(y) [negated goal]
  12. -q(y) [superposition 1, 3]
  14. false [superposition 2, 12]
  witness: x = A, y = B
  theorem
  ```

  A value may have Skolem functions, and a `where` line then prints what the proof assumes of them. In
  [steamroller.txt](../examples/fol/steamroller.txt), the fox eats the bird:

  ```
  witness: x = sk4, y = sk6
  where fox(sk4), bird(sk6)
  ```

  These are the shortest clauses with the function, such as `-person(x) | mother(sk2(x), x)` for 'every person has a
  mother'. If there are none, the line names the variable that it replaces: `forall x # exists y # y = f(x)` has the
  witness `y = f(sk1)`, where `sk1 stands for x`. A `_` stands for any value.
  Not every proof finds a single value: `p(A) | p(B) => exists x # p(x)` has the witness `x = B or x = A`, and the
  goal also holds if the `exists` is replaced by the disjunction for these values. Values that the proof used but does
  not need are left out if a short search proves the goal without them. An `exists` inside the body of another one, such
  as `exists x # p(x) & exists y # q(x, y)`, has no witness of its own, unlike `exists x # exists y # ..`. The same
  holds for variables that are quantified together with a boolean variable.

  The differences between `--prove` and finite mode are described in
  [Finite mode and first-order proofs](finite_and_first_order.md).
- Typed formulas ([Types](syntax.md#types)) are proven by reading the declarations as axioms about the guards
  `(x: A)` of the typed binders, or by erasing the types if they are monotonic; see
  [Types](finite_and_first_order.md#types). [coffee.txt](../examples/fol/coffee.txt) is TPTP problem PUZ139_1, with a
  polymorphic `mixture`.

More puzzles in [examples/fol](../examples/fol): the barber paradox ([barber.txt](../examples/fol/barber.txt)), the
drinker paradox ([drinker.txt](../examples/fol/drinker.txt)), Lewis Carroll's animals puzzle
([animals.txt](../examples/fol/animals.txt)), Schubert's Steamroller
([steamroller.txt](../examples/fol/steamroller.txt)), the existence of a solution of a sudoku
([sudoku.txt](../examples/fol/sudoku.txt)), and groups in which every element is its own inverse
([boolean_group.txt](../examples/fol/boolean_group.txt)).

The prover proves the first-order problems of Pelletier's *Seventy-five problems for testing automatic theorem
provers* (1986) in [tests/prover.rs](../tests/prover.rs), including Andrews' challenge (problem 34) and the problems
with equality, and the group theory of [examples/group.txt](../examples/group.txt) and
[examples/right_identity.txt](../examples/right_identity.txt).

Limitations, compared with provers such as Prover9, E or Vampire: there is no indexing (every inference and
simplification scans all clauses), no backward demodulation, no AC-unification, and the term order and clause
selection are fixed. Larger problems, such as most of the TPTP library, are out of reach. [The TPTP puzzles](tptp_puzzles.md) describes
how the prover does on the puzzles of the TPTP library.
