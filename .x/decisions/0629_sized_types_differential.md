# Sized types differential

The proof lane compares generated programs with pinned Agda 2.8.0. This
record covers sized types. A wrong acceptance here can give a proof of ⊥:
a call whose size does not decrease, or subtyping in the wrong direction,
turns a loop into a definition. Guardedness without sizes is fuzzed by the
termination lane.

## What is tested

The "sized types differential" case in
[`sizes_test.ml`](../../agda-oxide/semantics/elab/constraints/sizes_test.ml)
generates 3,000 modules from seed 1 under `--sized-types`. Each declares
sized naturals `SNat`, the size-preserving `minus` and the division
`div0` that terminates only because `minus` preserves sizes, sized streams
with `repeat`, `smap`, and `take`, and `Conat` through a sized `Thunk`.
Then come one to four uses from eighteen templates. One time in four, the
template has one mistake:

- a size-preserving function and a division through it. The mistake
  gives `minus` the result `SNat ∞`;
- recursion through `minus x 1`. The mistake recurses through
  `fromN (toN x)`, whose size is `∞`;
- structural recursion on `SNat` that, by mistake, recurses on `ss x`;
- bounds `Size< (↑ ↑ i)`, `Size< i` through `j` and `k`, and `Size< i`
  for `j`. The mistakes are `↑ ↑ i`, `i`, and `↑ j`;
- `sz : SNat (↑ i)`, which by mistake is given `SNat i`;
- subtyping from `SNat i` to `SNat ∞` and to `SNat (↑ i)`, and from
  `Stream ∞` to `Stream i`. The mistakes go the other way;
- a productive `Conat`. The mistakes are `c {i} = c {i}` and a thunk
  that returns `c {i}` at the outer size;
- a stream whose tail is `tl (r n)` by mistake;
- `sz {∞}` and `sz {↑ ∞}`. The mistake is `sz {1}`;
- `∞`, `↑ ∞`, and `↑ ↑ ∞` at `Size< ∞`, and, as the mistake, a name of
  such a size used as its own bound;
- equations about `div0`, `pr`, `toN (fromN …)`, `take` and `smap` over
  `repeat`, and `hd (tl (tl …))`. The mistakes state a wrong value.

Pinned Agda 2.8.0 accepts 1,817 cases and rejects 1,183 with
`UnequalTerms`, `TerminationIssue`, and `CannotSolveSizeConstraints`.
agx agrees on every case. A draft run with an unparenthesised argument of
`fromN` had 214 cases rejected by both for that reason, so the numeral is
parenthesised.

A size used as its own bound is accepted when its name unfolds to `∞`
(`∞ < ∞` holds in Agda), so that mistake is not always one. Pinned Agda
and agx agree on each such case.

The test pins the verdicts and the digest of the sources.
`AGX_SIZES_DUMP`, `AGX_SIZES_SEED`, and `AGX_SIZES_COUNT` write the cases
of another seed to a directory with agx's verdicts.

This is executable conformance evidence on generated inputs. It does not
cover `--guardedness` together with sizes, size patterns in
`with`-clauses, `Size<` in data parameters other than `Thunk`, or the
inconsistency of `∞ < ∞` itself.
