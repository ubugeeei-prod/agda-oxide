# Inferring a path constructor below a later binder

Compare 9efa54690 (red22v) to the [constructor rule](../../../decisions/2390_constructor_coordinates.md)
on it (hit22v), pinned release OxCaml on an Apple M5 Pro. Run
`/usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact Cubical/PATH.agda`
from f92da774dd687f717fd0db4e095768e1b73c7a8f. The [runs](runs.tsv)
alternate in ABBA order with fresh processes and byte-identical successful output.

| Control | Elapsed | User CPU | Max RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −10.31% | −2.93% | −0.29% | +0.15% |
| Data.Nat.Properties | −13.64% | −2.44% | +0.11% | −0.38% |

The changes compare the means of two samples per build. Torus retired
slightly more instructions and Nat used slightly more peak memory.
Concurrent work limits conclusions about elapsed time.

Use the first accepted [regression](../../../../agda-oxide/semantics/elab/constraints/metas_test.ml)
in Demo.agda with the flags above plus `--eval-mode MODE --max-steps N`.
Each mode checks six definitions at 473 steps and reports resource exhaustion
at 472. The baseline reports an unsolved path at the default budget.
