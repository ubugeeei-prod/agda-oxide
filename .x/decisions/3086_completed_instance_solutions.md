# 3086. Retain completed instance names in local types and solutions

Reading a solved instance in a local type expanded the same 42 methods
repeatedly. Keep the name when the solution consumes only applications
and returns a closed, completed definition. Keep the normal readback
for projections, a partial application, an open body or a sealed name.

For a fresh full pattern on at most 32 variables, a completed nullary
call is closed and predates the metavariable. A wide eta-record can
retain that name on assignment. Preserve frozen variables, undo trails
and ordinary comparison of different fields. Tests exercise both
orders, rollback, an older meta and an incomplete definition.

Can sharing during termination checking restore the previous
FullReduction result? See the
[measurements](../bench/history/2026_12_21_completed_instance_solutions/README.md).
