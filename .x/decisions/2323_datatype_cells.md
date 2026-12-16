# 2323. Replay a field split on any unindexed datatype at a boundary

The [Boolean edges](2298_boolean_edges.md) and the
[refined cells](2303_refined_cells.md) compare a function-valued field
of a path one constructor at a time, but only when its input is Bool
or a higher inductive type. A field split on any other datatype was
still applied to a neutral input at the endpoint. Both sides then stayed
stuck at different heads and the checker rejected the definition.

Agda 2.8.0 checks the boundary of every clause after splitting.
It accepts these squares for a user datatype with two constructors,
including one defined by a catch-all clause. It also accepts a branch of
an outer natural whose field domain is a one-constructor datatype.

Use the existing constructor comparison for every defined datatype that
is not a record and has no indices. The comparison still requires the
compiled tree to split on that argument and to match every constructor
with its arity. Records stay whole because eta already exposes their
fields. Naturals keep their complete successor replay. An unsplit
function still uses ordinary conversion. The catch-all case follows the
expanded tree, which is what upstream checks.

Evidence: the new cases in `copatterns_path_fields_test.ml` failed at
i0 on main and pass now. Agda 2.8.0 with `--no-default-libraries`
accepts the two squares and the natural branch. It rejects a changed
constructor in the square and in the successor branch, where ag2o
reports the endpoint i0. The
[specification](../../agda-oxide/semantics/elab/clauses/copatterns_path_fields.agda)
states that agreement on each constructor gives pointwise agreement.
This is a property of the comparison, not a refinement proof of the
implementation.
