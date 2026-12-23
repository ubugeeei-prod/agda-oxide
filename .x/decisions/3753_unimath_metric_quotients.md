# Check metric quotients in agda-unimath

The proof of idempotence used to stop at line 178 when a level
join was still waiting on two implicit arguments. After the
[retry change](3752_pending_level_arguments.md), the release
candidate checked all 11 definitions in reference, cached, native
and projection modes with the original step budget. The same
sources passed the workspace check with 579 safe specifications
and 9,654 native tests.

Agda 2.8.0 independently checked the pinned module and its imports
from a clean export of the project with `--double-check` and
`+RTS -M4G -RTS`. It exited 0 in 1,189.67 seconds with 629.27
seconds of user CPU and peak RSS of 1,905,590,272 bytes.

Count only the quotient module here. The metric-spaces index needs
its own four-mode run.

See the [replay and cumulative inventory](../bench/history/2026_12_23_unimath_metric_quotients/README.md).
