# Dependent with differential

The proof lane compares generated programs with pinned Agda 2.8.0. This
record covers `with` on terms that occur in the types of other arguments,
and `rewrite`. Decision 0594 left both out. A with-function whose
abstracted types are wrong can accept a clause at the wrong type.

## What is tested

The "dependent with differential" case in
[`abstraction_test.ml`](../../agda-oxide/semantics/elab/clauses/abstraction_test.ml)
generates 3,000 modules from seed 1. Each defines `Vec`, `Fin`, a view of
ℕ, a decision `cmp` whose `same` carries an equation, `+-zero`, `+-suc`,
and `+-comm`. Then come one to four uses from sixteen templates. One time
in four, the template has one mistake:

- `with view n` and `with n`, with dotted patterns that refine the
  argument `n` of `Vec ℕ n` or `Fin n`, nested once. The mistakes give
  `nil` at a successor, use a variable that is not bound, return `i : Fin n`
  as `ℕ`, or state a wrong value of the nested function;
- `with cmp m n`, where `same refl` lets `eqv xs ys` compare vectors of
  one length. The mistake matches `same e`, which leaves the lengths apart;
- `with e | refl` for `e : m ≡ n`, with the refined variable dotted or
  not, and `with n + zero | +-zero n`, whose `refl` refines `n + zero`;
- `with isZero n`, which abstracts it in the type of `e : not (isZero n)
  ≡ isZero n` so that both branches are absurd. The mistake abstracts
  `isZero (suc n)`, which leaves `e` stuck;
- `with m + n | +-comm m n` and `with m < n`;
- `rewrite` by three equations in order, by `+-zero n`, by `e` or
  `sym e` to cast a vector, and by `e : m ≡ suc n` to produce `fz`. The
  mistakes drop an equation, reorder them, rewrite by `sym (+-zero n)`,
  rewrite by an unrelated equation, or rewrite by `sym e`, which does not
  expose the successor.

Pinned Agda 2.8.0 accepts 1,778 cases and rejects 1,222 with
`UnequalTerms`, `NotInScope`, `ImpossibleConstructor.UnifyConflict`, and
`UnsolvedConstraints`. agx agrees on every case. Agda accepts `refl`
under `with e` whether or not the refined variable is dotted. It also
accepts an absurd pattern for `i : Fin n` once `with n` gives `zero`.

Three drafts were corrected before the run. A duplicate clause was the
mistake in one template; agx rejects an unreachable clause where Agda
warns (decisions 0064 and 0504), so it gave 66 known wrong rejections. A
nested dot inside a dotted expression is an `InvalidDottedExpression`, so
it made one right variant always fail. A signature `∀ m n → m ≡ n → n ≡ m`
leaves the type of `m` unsolved, so it made another always fail. These
templates now use a type error, `.(suc zero)`, and `(m n : ℕ)`.

The test pins the verdicts and the digest of the sources.
`AGX_DEPENDENT_WITH_DUMP`, `AGX_DEPENDENT_WITH_SEED`, and
`AGX_DEPENDENT_WITH_COUNT` write the cases of another seed to a
directory with agx's verdicts.

This is executable conformance evidence on generated inputs. It does not
cover `with … in eq` (decision 0594 covers it), `rewrite` under
`--rewriting`, or `with` on terms under binders.
