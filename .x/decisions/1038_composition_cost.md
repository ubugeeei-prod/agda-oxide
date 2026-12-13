# Bound composition comparison

The face rule for mapped elements introduced in cd2ccdba also opened
systems over applied carriers. On AbelianizationAsCoeq, samples showed
nested calls to compare_faces under unify_composition and repeated
quotation. Memory grew beyond 13 GB before the run was stopped.

Restrict that rule to the target shape of Eval.split_composition.
Both carriers must name the same defined, non-record datatype with
no parameters or indices and empty spines. Still compare the level,
carrier, extent and base, and preserve the flexible-system fallback.
Use ordinary spine comparison for all other shapes. Leave comparison
of partial elements outside this rule unchanged.

The applied-carrier regression checks that the evaluator spends the
same steps as direct spine comparison and still rejects a changed base.
Supporting additional carriers will require bounding the work of
nested face substitution. AbelianizationAsCoeq still exhausts the
checker budget. See the [measurements and retained roots](../bench/history/2026_12_13_composition_cost/README.md).
