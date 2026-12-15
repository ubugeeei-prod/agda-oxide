# Record witnesses for paths of functors

[Decision 1277](../../../decisions/1277_path_witness.md) · [Additions](additions.txt) · [Checked paths](checked.txt) · [Cases](cases.csv) · [Control](control.csv)

On [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f),
the [previous 807](../2026_12_14_pair_path/checked.txt) plus two files
give **809 of 1,257** (64.36%). Replay the earlier inventory with the
reference evaluator. Local import drivers and direct roots produced
127 successful checks containing 832 path entries, 807 distinct.
Use the library root as the include directory and preserve its flags.

| New module under Cubical.Tactics.CategorySolver | Definitions |
| --- | ---: |
| Solver | 11 |
| Reflection | 4 |

The earlier check failed at Solver 43:20. Check Solver and Reflection
together with the following command from the project root. Reference,
cached, native and projection each printed both counts, with no
diagnostics. Examples stops at 24:7 on [restricted reduction](../../../decisions/1273_tc_reduction.md)
and is absent from the list.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" --include "$ROOT" \
  "$ROOT/Cubical/Tactics/CategorySolver/Solver.agda" \
  "$ROOT/Cubical/Tactics/CategorySolver/Reflection.agda"
```

Agda 2.8.0 accepted the original modules using the library flags.
In a separate copy of the source tree run `agda --no-default-libraries
-i . Cubical/Tactics/CategorySolver/Reflection.agda`. This checks Solver
as a dependency. Global `--double-check` fails earlier at Prelude 588:39
with ShouldBePath. As in the [square check](../../../decisions/0705_square_endpoint_oracle.md),
also copy each new module to the library root, rename it to match the
new file and prepend `{-# OPTIONS --double-check #-}`. Both copies passed
with ordinary dependency checking.

## Differential checks

Use the source from [the pointwise record test](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml)
with the safe, Cubical and lossy unification flags. Replace the goal,
the three arguments to `finish`, the lambda body and the path field
using [cases.csv](cases.csv). Run Agda 2.8.0 with `--no-libraries --safe
--double-check` and each evaluator in a separate process. The table
records exit codes. All agreed on five accepted and seven rejected
sources. The two newly accepted cases infer both endpoints or only
the right endpoint. The rejected examples include unsolved holes,
the wrong pointwise proof and a reversed path.

## Cost on equal results

Repeat the self case with names test0 through test95 in control.agda.
Agda accepted that file. Check eight copies per invocation with
`--jobs 1 --diagnostics compact` on Apple M2 Max with OxCaml 5.4.0+ox.
Each printed 114 definitions eight times with identical output.
Use `/usr/bin/time -lp` in before, after, after, before order for one
warmup round and four recorded rounds. The builds share the binder
projection fix. Concurrent changes to the unary code generator do not
run on this workload.

| Median of eight processes | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.10 | 0.11 |
| User seconds | 0.05 | 0.05 |
| Retired instructions | 1,074,476,394 | 1,083,372,034 |
| Peak RSS bytes | 21,905,408 | 22,339,584 |

Retired instructions rose 0.83% and median peak RSS rose 434,176 bytes.
The wall time difference is one timer tick.
