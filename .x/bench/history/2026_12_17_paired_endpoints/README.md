# Retrying paired endpoints during call comparison

Compare 8ed2050e4 (red22w) to the [endpoint rule](../../../decisions/2392_paired_endpoints.md)
on it (ends22w), pinned release OxCaml on an Apple M5 Pro. Run
`/usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact Cubical/PATH.agda`
from f92da774dd687f717fd0db4e095768e1b73c7a8f. The [runs](runs.tsv)
alternate in ABBA order with fresh processes and byte-identical successful output.

| Control | Elapsed | User CPU | Max RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −23.46% | +3.15% | −0.21% | −0.21% |
| Data.Nat.Properties | −9.57% | −6.98% | −0.23% | −0.15% |

Differences compare two sample means per build. Torus spent more CPU
time. Other builds ran concurrently and wall time varied substantially.

Run the first accepting [source](../../../../agda-oxide/semantics/elab/constraints/metas_test.ml)
as Demo.agda with the same flags plus `--eval-mode MODE --max-steps N`.
At the default budget the baseline leaves the line implicit. The candidate
checks three definitions in 1,331 steps in each mode and reports resource
exhaustion with one fewer step. TensorProduct checks 146 definitions
at default fuel. The unmodified Properties module next fails on a
nested copattern at line 544. It is not counted as covered.
