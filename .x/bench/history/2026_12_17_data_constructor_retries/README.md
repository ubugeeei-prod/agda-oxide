# Settlement after a data constructor is known

On the M5 Pro, build the CLI in the release profile with pinned OxCaml.
The [samples](runs.tsv) alternate ed1f39d9a (merged20e) with the
[retry change](../../../decisions/2382_data_constructor_retries.md)
on that revision (data20g), in ABBA order. From Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f run each root in a fresh
process with `/usr/bin/time -lp ag2o check --jobs 1 --include .
--diagnostics compact Cubical/PATH.agda`. Both roots had identical
stdout and success status.

| Root | Elapsed | User CPU | Max RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −9.62% | −3.64% | −0.64% | −0.46% |
| Data.Nat.Properties | −8.33% | −5.00% | +0.12% | −0.16% |

Each change compares the means of two runs. Timing on the shared host
varied substantially. For example, the last baseline Nat run beat both
changed runs on elapsed time. These are controls, not a general speedup
estimate.

For a deterministic comparison use the tree example in
[metas_test.ml](../../../../agda-oxide/semantics/elab/constraints/metas_test.ml).
Check the same nine declarations with a binary search over `--max-steps`
in each evaluator. The first success moved from 4,209 to 2,161 steps in
reference, cached, projection and native. Both builds reported resource
exhaustion one step below their respective thresholds.
