# Comparing two stuck calls on an empty type

Compare 1882879fa (red22u) to the [empty split rule](../../../decisions/2389_empty_eliminators.md)
on it (empty22u), pinned release OxCaml on an Apple M5 Pro. Run
`/usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact Cubical/PATH.agda`
from f92da774dd687f717fd0db4e095768e1b73c7a8f. The [runs](runs.tsv)
alternate in ABBA order with fresh processes and byte-identical successful output.

| Control | Elapsed | User CPU | Max RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −26.68% | −1.38% | −0.02% | −0.46% |
| Data.Nat.Properties | −8.77% | −5.00% | +0.14% | −0.59% |

Differences compare two sample means. Nat used slightly more peak
memory. Concurrent builds affected elapsed time. These measurements
are regression controls and cannot establish a general speedup.

The [focused test](../../../../agda-oxide/semantics/elab/constraints/metas_test.ml)
puts the implicit argument of `empty` under a call with no reduction rule.
Use the accepting source in Demo.agda with the same command and
`--eval-mode MODE --max-steps N`. All modes check ten definitions at
99 steps and exhaust the budget at 98. The baseline rejects the source
at the default limit.
