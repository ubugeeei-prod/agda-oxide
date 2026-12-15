# Lossy inference through a projected path

The unmodified `Cubical/Homotopy/HiltonMilnor.agda` from f92da774
passed with 29 definitions in reference, native, projection and cached
modes. Agda 2.8.0 also accepted the original with the library flags.
Run `ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/Cubical/Homotopy/HiltonMilnor.agda`.

The [argument retry](../../../decisions/1149_lossy_path_pruning.md)
lets the reduced Hilton–Milnor example choose the correct injection.
Retry alone worked when the carrier of the equality was written
explicitly. An inferred carrier also required preserving nested calls
while assigning a metavariable.

For the equal-output control, take the positive example from
[pragmas_test.ml](../../../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
with `typ D × typ E` and `snd`. Name the file and module `maps`.
Supply `{B = λ _ → typ D × typ E}` immediately after `map` in the
body of `lemma`. Repeat just the parameterized module, including
`pair` and `lemma`, as R0 through R127. Agda 2.8.0 accepted this input
with `--double-check`. Each Ag2O process reported 266 definitions.

Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact maps.agda`
on Apple Silicon with the pinned compiler. After one warmup pair,
alternate the order across [seven measured pairs](maps.csv). Other
checks ran concurrently. The table reports medians.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| 615, before | 0.03 | 0.02 | 21,790,720 | 279,123,638 |
| 627, carrier retention and retry | 0.03 | 0.02 | 22,020,096 | 303,840,835 |

Retired instructions increased by 8.9% and peak memory by 224 KiB.
Elapsed and user time matched at the timer's displayed precision.
