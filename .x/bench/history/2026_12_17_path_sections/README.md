# Path maps with an overloaded section

Compare release binaries from 4d9832a3c (red20r) and the
[section change](../../../decisions/2384_path_sections.md) on that
revision (maps20s) on an M5 Pro with pinned OxCaml. From Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f run each process with
`/usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact
Cubical/PATH.agda`. Success and stdout match on both controls.

| Root | Elapsed | User CPU | Max RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −33.56% | +2.02% | +1.48% | −0.18% |
| Data.Nat.Properties | +9.68% | 0.00% | −0.18% | +0.26% |

Mean changes over two [samples](runs.tsv) per build in ABBA order.
Scheduling varied on this shared host. The baseline Torus times span
4.73–10.02 seconds. Its two new runs took more user CPU time and memory.
The Nat controls were short enough for a single noisy run to change
the sign of the result.

Run the first positive [test](../../../../agda-oxide/semantics/elab/expressions/head_order_test.ml)
as a standalone Demo module with `--safe --cubical`. It failed with
an ambiguous constructor on the baseline. All four modes now check nine
definitions at 249 steps and report resource exhaustion at 248.
