# Resume partially applied functions after a blocked rewrite

In Abstract Binding Trees, applying an extended substitution at a
successor should call its tail. After five arguments (including the
module parameters) an attempt to rewrite `_•_` could wait on an abstract
function in the prefix. Appending the sixth argument to that blocked
spine kept the ordinary successor clause from running. As a result
`seq-defᵗ` found no matching occurrence at line 243 of SystemFSafe.

Resume the global call if the head has rewrite rules and its checked
clause tree still requests an argument after one plain binder per
supplied application. Charge each visited binder. A projection, a
split or a body in that prefix prevents this retry. Keep the existing
public-rule path for functions with withheld bodies. No blocker is
treated as evidence that a rewrite succeeded.

The reduced example supplies an abstract natural before the index.
Both clauses compute after the change. Agda 2.8.0 with double checking
and all four release modes agree on the positive and negative cases.
The previous release rejected the zero branch in all four modes.
All twelve previously recorded roots under `src/rewriting` checked
again in reference mode. The pinned SystemFSafe proof checked 94
definitions in each mode. Do any other function prefixes require a
retry after a computed binding?

See the [control measurements](../bench/history/2026_12_22_partial_rewrite_blockers/README.md).
