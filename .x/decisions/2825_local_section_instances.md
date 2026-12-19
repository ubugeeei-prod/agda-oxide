# 2825. Restore local instances when replaying a section

CommAlgebra.Base at 70:29 passes a multiplication section to
dependent congruence. The section waits for its domain. Its local
instance disappears at the end of the let, before the pending
application can request it.

Keep the existing immutable list of scoped instances beside the
lexical scope in the postponed lambda. Install it for the replay and
restore the caller's list on success or exception, following postponed
records and constructor operands. This leaves the delay policy intact.

The reduced case agrees with Agda 2.8.0 on the successful local
instance and the missing instance in all four modes. Previously both
reported a missing instance. Quotient.Base now reaches the solver
macro at 160:57 and refuses to inspect a withheld reflection. See the
[control](../bench/history/2026_12_20_cubical_local_sections/README.md).
