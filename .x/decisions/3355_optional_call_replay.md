# Stop optional call inspections that require replay

A completed record builder can repeat its inputs in multiple fields.
The solver first tries to prove equality by inspecting the original
arguments. Once a branch needs solving, that optional walk cannot
certify equality, even if every later argument matches. Stop there,
restore the entry depth and use the existing comparison of the images.
Never infer equality or assign a meta from the abandoned read.

Only the optional inspection in `inspected_call` requests this exit.
A mandatory partial-spine check still needs a complete read before
replaying the solve. Nested argument frames restore their own depth.
A resource error is distinct from this local exit and still propagates.

The regression duplicates erased evidence into both fields and drops
a depth-16 neutral tree. On 80fdb8c76 the new test exhausted 4,096
steps in the inspection. The changed solver resolves the evidence from
the images within that budget, leaves no pending equations and restores
both counters. Equality's `Erased/Level-1` still exhausts the package
budget in comparisons before a replay request. No coverage is claimed.

See the [control measurements](../bench/history/2026_12_21_optional_call_replay/README.md).
