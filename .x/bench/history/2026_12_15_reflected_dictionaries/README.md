# Checking generated dictionaries

Starting from the reflected dictionary regression in termination_reduction_test,
use the same imports, Show and argument helpers, and module name Fields.
Generate 80 copies of the unquoteDecl, suffixing dict and worker with
1 through 80. In the successor branch return the successor of the
variable directly. Prove `show {{dict80}} 2 ≡ 2` by refl. This retains
constructor forwarding while removing recursion, so both checkers can
verify all 167 definitions. Agda 2.8.0 also double-checked the control.

The [eight alternating pairs](samples.csv) use the development build
from 54823bccb (trial) and that tree with the termination change (dict)
on arm64 macOS and the pinned OxCaml 5.4.0+ox. Each process ran
`check --jobs 1 --diagnostics compact Fields.agda` under `/usr/bin/time -lp`
and reported identical output. Median user CPU was 30 ms in both builds.
Two pairs had higher wall time after the change. Mean instructions
fell 1.62%, dominated by a slow start on the first baseline. The other
seven pairs differed by less than 0.5% each. No speed claim.
