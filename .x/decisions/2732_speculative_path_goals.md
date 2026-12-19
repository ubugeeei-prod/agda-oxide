# 2732. Local domains in speculative path macros

Traversing a reflected lambda with extendContext can allocate a
temporary domain and level. Track just that pair for an unknown
binder, include it in nested checkpoints and allow both to stay open
only when the trial returns false. Keep the existing escape check on
the result. Keep unrelated holes, pending equations and committed
trials subject to the ordinary checks.

For a path in a parameterized module, recover the signature at
the initial hole when the binders still occupy their original slots.
Require the direct clause body, an unchanged environment, a rigid
variable at each slot and conversion to the goal.

The specification models which pending work can be discarded.
Agda and the release accept nested unused domains on rollback and
reject committing them. The release still refuses an unrelated open
checkType hole on rollback even though Agda allows it. See the
[control](../bench/history/2026_12_19_speculative_path_goals/README.md).
