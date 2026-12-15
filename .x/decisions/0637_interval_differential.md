# Interval differential

The proof lane compares generated programs with pinned Agda 2.8.0. This
record covers the interval of `--cubical`: conversion of interval
expressions under a path, endpoint reduction, and the boundary check of a
path lambda. If two different interval expressions are equated, `p r`
and `p s` become equal for a path `p`, which is a wrong acceptance.

## What is tested

The "interval differential" case in
[`elab_test.ml`](../../agda-oxide/semantics/elab/driver/elab_test.ml) generates
3,000 modules from seed 1. Each has a path `p : x ≡ y` as a module
parameter, with one to four items:

- `p r ≣ p s` by `refl` for `i j k : I`, where `r` has depth up to three
  over `i`, `j`, `k`, `i0`, `i1`, `∧`, `∨`, and `~`. `s` comes from `r` by
  up to three laws of De Morgan algebras at the root: commutativity,
  double negation, De Morgan's laws, idempotence, absorption,
  distributivity, units, annihilators, and negated constants. One time
  in three, one of the steps is not a law. It may swap `∧` and `∨`, drop
  a negation, rename a variable, or rewrite `a ∧ ~ a` to `i0` or
  `a ∨ ~ a` to `i1`;
- `p r ≣ x` or `p r ≣ y` for a closed `r`, at the right endpoint three
  times in four;
- `q i = p r` against `x ≡ y` or `y ≡ x`, for `r` over `i`, which Agda
  accepts when the boundary of `r` matches.

Pinned Agda 2.8.0 accepts 1,080 cases and rejects 1,920, all with
`UnequalTerms`. agx agrees on every case. Both treat the interval as a
free De Morgan algebra. They reject `p (i ∧ ~ i) ≣ p i0` and also the
Kleene law in the form `p ((i ∧ ~ i) ∨ (j ∨ ~ j)) ≣ p (j ∨ ~ j)`.

The test target now also links `agx-source-cases` and
`agx-semantics.check`. The test pins the verdicts and the digest of the
sources. `AGX_INTERVAL_DUMP`, `AGX_INTERVAL_SEED`, and
`AGX_INTERVAL_COUNT` write the cases of another seed to a directory with
agx's verdicts.

## Transport and composition are left out

A probe found these wrong rejections:

- `transp (λ i → List ℕ) i0 (a ∷ [])`, which Agda reduces to `a ∷ []`;
- `transp` at `List (B i)` and at `Σ (B i) (λ _ → ℕ)`;
- `hcomp` at `ℕ` on `suc`, which Agda pushes under the constructor.

`transp` at a function type agrees with Agda. Generated `transp` and
`hcomp` terms over data types would mostly measure these known
refusals, so they wait for the cubical lane.

This is executable conformance evidence on generated inputs. It does not
cover `PathP` over a varying type, `primPOr` systems, `Partial`, or
`Glue`.
