# Comparing composed path endpoints

On an Apple M5 Pro compare a1495a202 (red22q) with the
[change](../../../decisions/2387_composed_endpoints.md) on that revision
(bq22c). Both use pinned OxCaml in the release profile. For each root in
Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f the command was
`/usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact Cubical/PATH.agda`.
The [ABBA runs](runs.tsv) use fresh processes, identical inputs and
byte-identical successful output.

| Control | Elapsed | User CPU | Max RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −25.13% | +2.87% | −0.29% | −0.12% |
| Data.Nat.Properties | +9.68% | +2.50% | +0.37% | +0.18% |

Each change compares two sample means. Both controls spent more CPU
time. Concurrent builds affected the elapsed times, particularly the
12.30 s first Torus sample. These controls do not establish a speedup.

For the [inverse test](../../../../agda-oxide/semantics/elab/clauses/point_endpoints_test.ml)
write the accepting module to Demo.agda. Use the same command with
`--eval-mode MODE --max-steps N Demo.agda`. The baseline rejected
the endpoint at the default limit. With the change each mode checks
nine definitions at 466 steps and reports resource exhaustion at 465.
This threshold includes the imports.
