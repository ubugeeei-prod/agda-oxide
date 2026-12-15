# Solved carriers in homogeneous compositions

[Decision 1281](../../../decisions/1281_composition_carrier.md) · [Addition](additions.txt) · [Checked paths](checked.txt) · [Samples](control.csv)

The [previous 809 checks](../2026_12_14_path_witness/checked.txt) on
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
plus `Cubical.Experiments.ZCohomologyOld.KcompPrelims` give **810 of
1,257** (64.44%). The new file previously failed at 172:15. Reference,
cached, native and projection each checked 42 definitions without
diagnostics. Run each mode with the upstream library flags intact.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" --include "$ROOT" \
  "$ROOT/Cubical/Experiments/ZCohomologyOld/KcompPrelims.agda"
```

The [source test](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
defines a two-point type with a loop and a function swapping the
points. Agda 2.8.0 under `--no-libraries --double-check` and all four
evaluators agreed on seven sources. The inferred and explicit carriers
both pass. Only the explicit one passed before. All four negative cases
in the test and a fifth using `test : (i j : I) → fill b j ≡ fill b j`
with `test i j = lemma f a i` were rejected.

## Equal-output controls

Compare native OxCaml 5.4.0+ox binaries at `f3fc9541` before and after
the evaluator change on arm64 macOS. Warm each process variant once,
then run four alternating pairs using
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact FILE`
in reference mode. Both builds printed identical success output.
Agda 2.8.0 also checked both workloads.

Use the source through `lemma`, then generate 384 fresh names
`test0` through `test383` for each control. For Explicit, repeat
the explicit-carrier case (392 definitions). For Inferred, add
`first : {x y : S} → x ≡ y → S` with `first {x} p = x` once and
use `testN : I → S` with `testN i = first (lemma f a i)` for
each name (393 definitions).

| Control | Median instructions before | After | Median RSS bytes before | After |
| --- | ---: | ---: | ---: | ---: |
| Explicit | 255,863,408 | 255,975,418.5 | 20,635,648 | 20,643,840 |
| Inferred | 231,957,676 | 224,161,285 | 19,800,064 | 19,955,712 |

Retired instructions rose 0.044% on Explicit and fell 3.36% on
Inferred. Median peak RSS increased on both. All medians were 0.02 s
wall and 0.01 s user at the timer's resolution.
