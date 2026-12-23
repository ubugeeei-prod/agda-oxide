# Observe projected family arguments only during inspection

A Pisano period profile reached `Eval.observed_spine` while comparing
datatype arguments. Observing a retained operand can reduce a pending
call, including all work needed to expose its head. The shortcut for
projected relations only applies during inspection, but the tuple
match evaluated both spines before dispatching on the comparison mode.

Dispatch on the mode first. Read and Solve still return false here,
leaving the ordinary datatype comparison in charge. Inspect observes
both spines and keeps the same relation and rigid prefix checks.

The regression uses a deferred identity call. Before the change, the
pending cell contained a reduct after Read and Solve. It now stays
empty until Inspect, which still forces it. All four evaluators passed
in the 444-case unification suite.

The pinned `elementary-number-theory/pisano-periods.lagda.md` reference
check still exhausted its budget at 177:9 in 55.73 user seconds with
3,286,040,576 bytes peak RSS. A separate comparison forces the argument
again. The next question is how to preserve a scoped application through
a solution without expanding the proof. No coverage credit is claimed.

See the [control measurements](../bench/history/2026_12_23_projected_family_observation/README.md).
