# Separate metavariable assignment and stuck-family inference

Move pattern spines, scoped assignment, variable narrowing and datatype
argument restriction to Unify_metavariables. Stuck-family inference uses
these operations and receives the existing conversion predicate for
checking companion equations. The companion search retains the ordered
short-circuit traversal and the fuel charge at every examined equation.

The new modules occupy 374 and 640 lines. Unify now occupies 4,996
lines. The 252 native cases passed with identical progress and result
output. Both colocated specifications passed with Agda 2.8.0. The two
pairs of repeated native samples measured equal allocations in 71 cases
and 704 fewer bytes in the projected companion-equation case.

[Measurements](../bench/history/2026_12_15_unify_inference/README.md)
