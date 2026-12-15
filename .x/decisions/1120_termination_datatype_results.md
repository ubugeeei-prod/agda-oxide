# Stop reading a termination telescope at a datatype

Termination checking remembers domains for index refinements and
expands function results with fresh arguments. Once the codomain has
a datatype head, no branch refinement can turn that head into a Pi.
Keep the last domain and continue walking the clause for calls.

Recognize direct datatype applications and a single visible alias
with exactly as many binders as supplied arguments. The alias body
must have a datatype head without inspecting an argument. Bound
each spine walk to 32 arguments. Fall back on splits, partial
applications, primitives, rewriting and syntax capture.

[Tests](../../agda-oxide/semantics/elab/datatypes/termination_test.ml) compare
mutual recursion through a datatype alias and through a function
alias. Both decreasing cases pass. Keeping the same argument in
either cycle fails. All four modes agree with Agda 2.8.0 under
safe double checking.

[GroupPath measurements](../bench/history/2026_12_13_group_targets/README.md)
show lower cost through the second group equivalence. The path
itself and the cost of repeatedly opening its endpoints remain open.
