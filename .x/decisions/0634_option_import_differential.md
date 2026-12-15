# Option import differential

The proof lane compares generated programs with pinned Agda 2.8.0. This
record covers OPTIONS pragmas across imports. A module checked with
`--safe` or `--without-K` that imports one checked without them can use
K or a postulate, so a missed `CoInfectiveImport` is a wrong acceptance.

## What is tested

The "option import differential" case in
[`options_test.ml`](../../agda-oxide/semantics/elab/options/options_test.ml)
generates 3,000 chains of two or three modules from seed 1, each
importing the one before and using its value. A module takes up to two
flags. One time in two, it takes instead the flags of the module it
imports, with one flag added or removed. The flags are `--safe`,
`--without-K`, `--with-K`, `--cubical-compatible`, `--sized-types`,
`--no-sized-types`, `--guardedness`, `--no-guardedness`, `--prop`,
`--rewriting`, `--cubical`, `--erased-cubical`, `--erasure`,
`--erased-matches`, `--level-universe`, `--no-universe-polymorphism`,
and `--exact-split`. One time in eight, a module also matches `refl`
against `x ≡ x`, which needs K. Another time in eight, it postulates a
type, which `--safe` refuses.

Only the last module of a chain is checked, so an error in an imported
module rejects the case. Pinned Agda 2.8.0 accepts 932 cases. It rejects
2,068: 1,146 with `CoInfectiveImport`, 774 with `InfectiveImport`, and the
rest with `SplitError.UnificationStuck` (K under `--without-K`, which
`--cubical` and `--cubical-compatible` imply), `SafeFlagPragma`,
`SafeFlagPostulate`, and `CubicalNotErasure`. agx agrees on every case.
In both, a module with `--no-universe-polymorphism` cannot import
`Agda.Builtin.Equality`, which is universe polymorphic. agx
reports this first in 386 cases.

A first draft drew from twenty flags. agx refuses `--two-level`,
`--cumulativity`, `--guarded`, `--polarity`, `--flat-split`, and
`--cohesion` as unsupported. These refusals are wrong rejections, not
wrong acceptances, so those flags were left out. A second draft turned
each flag on one time in nine. It had 85 accepted cases in 3,000, which
is too few to be informative.

The test pins the verdicts and the digest of the sources. The test target
now also links `agx-source-cases` and `agx-semantics.check`.
`AGX_OPTIONS_DUMP`, `AGX_OPTIONS_SEED`, and `AGX_OPTIONS_COUNT` write
every module of the cases of another seed to a directory, with agx's
verdicts on the last module of each.

This is executable conformance evidence on generated inputs. It does not
cover the unsupported flags above or options given on the command line.
It also does not cover `--safe` together with flags that `--safe` allows
only in some combinations.
