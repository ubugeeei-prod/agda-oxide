# Forwarded path images in lossy conversion

[Decision 1403](../../../decisions/1403_forwarded_paths.md) · [Samples in execution order](samples.csv)

On Darwin arm64, build `32a613bd` and the same sources with only
`unify.ml` changed using OxCaml 5.4.0+ox and
`dune build --profile release -j 2 agda-oxide/bin/ag2o.exe`.
Use Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` at ROOT.
Use the same working directory and paths for both builds. SCRATCH holds
the reduced inputs described below. Each row ran in a fresh process on a
shared machine, with the default checking budget. The default mode is
reference. Set MODE explicitly for the other modes.

```sh
/usr/bin/time -lp "$AG2O" check --jobs 1 --diagnostics compact \
  --include "$ROOT" --include "$SCRATCH" --eval-mode "$MODE" "$ROOT/$SOURCE"
```

## Completed files

All nine original modules produced identical checked paths and definition
counts. Five alternating pairs on `Cubical/Data/IterativeSets/OrderedPair.agda`
checked its 10 definitions each time. Median retired instructions fell
from 13,812,505,187 to 10,067,438,096 (27.1%). Median user CPU time fell
from 1.41 to 1.07 seconds. Median maximum RSS fell from 156,221,440 to
153,354,240 bytes. Cached, native and projection each saved over 26% of
instructions in a single pair. Projection used 1,179,648 more bytes of RSS.

The other eight reference pairs were controls. Changes in instructions
were within 0.6% in either direction. The largest increase in user CPU
time was 8.37 to 8.48 seconds on `WedgeConnectivity`. The 500-step check
of OrderedPair still reported resource exhaustion in all four modes.

## GroupPath and the smaller controls

Start each probe with lines 1–40 of
`Cubical/Algebra/Group/GroupPath.agda`, including a fresh module name.
Carry over the library options `--cubical --no-import-sorts
-WnoUnsupportedIndexedMatch --guardedness` and `--lossy-unification`.
For the prefix also keep `--safe`. Run the same command on the scratch
file in reference mode.

- `composition.agda` appends lines 41–54 and 140–158. Both builds checked
  61 definitions. In two alternating pairs the control retired 73.508G
  and 73.565G instructions, and the candidate 47.476G and 47.457G.
- `swapped.agda` makes the two maps endomorphisms of G and reverses
  their order on the right of the claim only. Both reached the default
  budget, after 65.134G and 67.926G instructions respectively. This does
  not demonstrate rejection.
- `concrete_ua.agda` appends lines 41–54 and 140–141, postulates
  `uaCompGroupEquiv` and `isGroupoidGroup` at the types on lines 151–152
  and 171, then appends lines 177–206. Both exhausted the budget. On
  this incomplete check, instructions rose from 59.797G to 66.388G and
  maximum RSS rose from 369,868,800 to 629,948,416 bytes.
- `group_prefix.agda` keeps all lines through 158. The control exhausted
  the budget and the candidate checked 114 definitions. The entire original
  module still exhausted the budget in both builds. No prefix contributes
  a module to the coverage inventory.

For the diagnostic count in the decision, record remaining fuel around
the final inspection in `lossy_compare`, including on exceptional return.
In the unoptimized concrete probe the equality call at origin 1044 made
seven assignments, created no metavariables and reached zero fuel inside
the inspection.

## Semantic controls

Use `--safe --cubical --lossy-unification`. Import Agda.Builtin.Cubical.Path
as P and Agda.Builtin.Bool as B. Define the following copy function.

```agda
copy : ∀ {A : Set} {a b : A} → P._≡_ a b → P._≡_ a b
copy p = p
```

In separate files check `probe x y p = copy p` with type
`(x y : B.Bool) → P._≡_ x y → P._≡_ x y`. Substitute y x, x x and y y
as the final endpoints for three negative controls. Also check
`probe : (x y : B.Bool) → P._≡_ x x` with `probe x y i = x` and then
with body y. Agda 2.8.0 with `--no-libraries --double-check` and both
checker builds in all four modes agreed on two acceptances and four
rejections. The changed boundary failed at i0.

The native core suite passed 453 cases. Agda 2.8.0 double-checked
`unify.agda`, and the checker verified 1,073 definitions with `--safe`.
