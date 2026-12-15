# Local path types and family calls after a split

Ag2O checked all 28 definitions in the unchanged
`Cubical/Homotopy/EilenbergMacLane/WedgeConnectivity.agda` at f92da774.
The baseline failed on line 107 at a second interval pattern. A reference
run with the default limits took 22.87 seconds and peaked at 2,165,538,816
resident bytes. Run
`ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/Cubical/Homotopy/EilenbergMacLane/WedgeConnectivity.agda`.

Agda 2.8.0 with `--double-check` and Ag2O in reference, cached, native
and projection modes agreed on all 27 reduced cases for
[decision 1157](../../../decisions/1157_local_path_types.md). Eight
checked and nineteen failed. A 500-step limit on the ordinary function
example gave a resource error.

## Coverage

The [cumulative list](checked.txt) adds WedgeConnectivity to
[771 modules](../2026_12_14_hopf/README.md), for a lower bound
of 772 of 1,257 modules (61.42%). The combined build on f1f5fbf2
also checked all 28 definitions. Agda 2.8.0 accepted the original
with the library flags. The dependent GroupStructure module still
stops at line 182, column 29.

## Equal-output controls

On Apple Silicon with the pinned OxCaml compiler, compare the baseline
at ef3a0630 with the same build plus the changes above and shared
signature quotation. Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact FILE`
once per binary to warm up and then in seven alternating pairs, changed
build first on odd pairs. Other verification ran concurrently. Each pair
had identical output. All four sources checked with Agda 2.8.0.

* [paths.agda](paths.csv) uses the first
  [local path test](../../../../agda-oxide/semantics/elab/clauses/definitions_test.ml)
  in module `paths` with the first endpoint annotated
  `λ (i : I) → f i`. Keep the three imports once and repeat the
  definitions with suffixes 0 through 159 on `outer`, `test` and `use`
  and their references, for 480 definitions.
* [slots.agda](slots.csv) uses the
  [blocked family test](../../../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
  in module `slots` with `--safe --lossy-unification`. Keep the imports,
  `P`, `F` and `pt` once. Repeat the two split examples in order, replacing
  `test` by `before` and `after` with suffixes 0 through 239. Supply
  `(pt {suc zero} {p})` in each successor branch, for 483 definitions.
* [orders.agda](orders.csv) repeats the
  [clause module test](../../../../agda-oxide/semantics/elab/declarations/declarations_test.ml)
  in module `orders`. Keep the imports once, suffix `pick`, `aux` and
  `goal` and their references with 0 through 159, and retain the
  successful body and application. For the first three clauses use
  `pick zero n P x`, `pick (suc k) zero P x` and
  `pick (suc k) (suc n) P zero` with result `zero`. Both builds check
  all 480 definitions.
* [generalized.agda](generalized.csv) uses the same imports and family
  as the slots example in module `generalized`. Keep `private variable pp : P`
  once and repeat the generalized example with suffixes 0 through 239
  on `use` and `goal` and their references. Keep the inferred domain
  `(x : _)` and supply `(pt {suc zero} {p})`, for 483 definitions.

| Input | Build | Median wall s | Median user s | Median peak RSS bytes | Median instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Paths | Baseline | 0.01 | 0.01 | 20,627,456 | 161,204,196 |
| Paths | Changed | 0.02 | 0.01 | 20,627,456 | 161,483,606 |
| Slots | Baseline | 0.02 | 0.02 | 22,282,240 | 234,809,657 |
| Slots | Changed | 0.02 | 0.02 | 22,265,856 | 236,158,921 |
| Orders | Baseline | 0.02 | 0.02 | 21,774,336 | 232,034,341 |
| Orders | Changed | 0.02 | 0.02 | 21,741,568 | 232,588,876 |
| Generalized | Baseline | 0.02 | 0.01 | 20,807,680 | 175,331,716 |
| Generalized | Changed | 0.02 | 0.01 | 20,856,832 | 176,938,669 |

Median instructions increased by 0.17%, 0.57%, 0.24% and 0.92%
respectively. The paths took one more timer tick at the displayed
precision. Median peak RSS changed by at most 48 KiB.
