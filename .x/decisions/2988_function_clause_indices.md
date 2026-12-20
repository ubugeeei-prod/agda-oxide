# 2988. Infer the predecessor of a blocked function index

Extend [the nullary case](2562_blocked_function_index.md) when
clause inversion exposes a unary recursive constructor. Require
an ordinary unindexed datatype with no parameters, a relevant
explicit field of that datatype and a fresh unfrozen field in the
trial. Retain only the constructor choice. Roll back the probe,
create a fresh field in the caller's scope and check that replay
exposes a function. Adopt the new field and register its expected
type only on success. Decline a nested speculative assignment that
could outlive the session obligation.

The adjacent Agda example checks the inferred application against
an explicit index. Tests cover incompatible indices, unsolved
fields and resource exhaustion. Which other blocked applications
need a scoped field obligation? See the
[measurements](../bench/history/2026_12_21_function_clause_indices/README.md).
