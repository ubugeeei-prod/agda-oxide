# Separate index fields, equations and unification

Keep field and cycle checks in Index_fields and the two mutually recursive
unifiers in Index_unification. Keep constructor opening beside the code
that derives equations and enumerates cases. Indices retains the public API,
path checks and exclusion search. The longest implementation is 660 lines.

An empty equation list already returns the unchanged context without
instantiating a telescope. Check for that case after combining the indices
and targets, preserving the arity check. Only prepare the eta binder walk
for a lambda. These choices removed the initial
[allocation increase](../bench/history/2026_12_15_indices_modules/README.md).

The original inferred interface accepts the new implementation. All 75
case bodies and their progress trace are preserved. Split the specifications
by responsibility, retaining their names through explicit public imports.
The four files passed upstream Agda with safe double checking and ag2o in
all four evaluation modes.
