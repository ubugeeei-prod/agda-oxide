# Check abelianization of groups in agda-unimath

Count the abelianization module after both expensive checks
completed. The [pruning change](3758_mapped_pruning_inputs.md)
reached the naturality proof and [opening the telescope directly](3759_termination_identity_environment.md)
let the termination checker finish. Reference, cached, native and
projection modes agreed on 46 definitions under default budgets.
The combined workspace at c190b496d with the termination change
passed 621 safe specifications and 8,959 native tests.

Agda 2.8.0 accepted the pinned root again after removing its own
interface in the exported project. With existing dependency
interfaces and `+RTS -M4G -RTS`, the run used 16.77 seconds wall
time, 13.10 seconds of user CPU and 1,105,870,848 bytes peak RSS.

The group-theory index imports this module. Keep it separate until
all four evaluators have checked the index itself.

See the [replay and cumulative inventory](../bench/history/2026_12_23_unimath_abelianization/README.md).
