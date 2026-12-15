# Check a transport parent directly on values

For a second projection of a transport, the record opened at a fresh
point can mention a second, fresh parent. Before moving the field,
check its universe and domain for that parent. An occurrence in either
one retains the original transport and both projections.

The [demand experiment](0989_dependent_demand.md) found this work in
Slice.Base. In cached and native evaluation, walk the values that would
be read back and stop on the first occurrence. At depth d below the
initial read, a rigid variable at level v has index parent + d − v.
The free variable test asks for index d, so comparing v to parent is
sufficient at every depth. Open closures with the ordinary fresh rigid.
Read spines, constructor fields, levels, sorts and Pi tactics. As in
free_in, lambda tactics do not count. Preserve the quotation force
policy, including the current solutions and blocked heads. Charge depth
for each visited value. Keep no result across calls, and use ordinary
readback in reference, projection, capture and rewrite contexts.

[Tests](../../agda-oxide/semantics/core/eval/eval_test.ml) compare the query
with the syntax oracle and exercise nested projection, delayed solution,
rollback and the depth limit. These are executable checks. The
[measurements](../bench/history/2026_12_13_projected_demand/README.md)
show a modest allocation saving. Larger gains depend on the other
consumers of the projected line.
