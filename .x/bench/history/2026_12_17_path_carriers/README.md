# Checking transport after inferring a path carrier

Compare be6037c28 (red22r) to the [settlement change](../../../decisions/2388_path_carriers.md)
on it (path22s), pinned release OxCaml on an Apple M5 Pro. Run
`/usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact Cubical/PATH.agda`
from f92da774dd687f717fd0db4e095768e1b73c7a8f. The [runs](runs.tsv)
alternate in ABBA order with fresh processes and byte-identical successful output.

| Control | Elapsed | User CPU | Max RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −7.54% | +1.06% | +0.65% | −0.67% |
| Data.Nat.Properties | +9.84% | −4.65% | −0.04% | +0.35% |

These differences compare two sample means per build on a shared machine.
Torus used more CPU and peak memory. Nat was slower by elapsed time. The
controls give no consistent direction for speed.

For the [focused regression](../../../../agda-oxide/semantics/elab/expressions/head_application_test.ml)
write the first accepting source to Demo.agda. Check with
`--eval-mode MODE --max-steps N` and the same CLI flags as above.
The baseline reports an unsolved implicit argument with the default budget.
Each mode now checks eight definitions with 471 steps and reports a resource
error at 470.
