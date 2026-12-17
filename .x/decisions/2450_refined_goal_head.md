# Reflecting a fixed datatype after index refinement

A refl pattern can solve an index by a term whose syntax is unavailable.
For a direct clause hole, traverse the checked signature under matching
binders. If the result has a fixed datatype head and the inferred type has
the same head, a tactic can inspect that name. Keep the entire argument
list withheld. Conversion and checking of the returned proof still apply.

Agda 2.8.0 with double checking and the four evaluators accept a tactic
matching equality, reject one matching Nat and reject an invalid refl.
Agda also accepts a fourth tactic inspecting the argument list. Ag2O
deliberately refuses that last case until the syntax can be recovered.
The focused suites passed 557 cases including the differential check.

See the [control measurements](../bench/history/2026_12_18_refined_goal_head/README.md).
