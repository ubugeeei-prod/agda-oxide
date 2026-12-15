# Follow completed point branches down a constructor chain

The [one-step rule](1244_nested_points.md) left the endpoint
`inc (dec (inc x))` blocked. The same equation applies once per
constructor when each branch passes its only field to the owner.
A tail-recursive walk reads one field and charges one step each
time. It rechecks datatype, arity and completed branch at every
constructor. If any check fails, retain the original blocked call.
Only a bare variable ends a successful walk. Rebuild the call once.

The [Chain proof](../../agda-oxide/semantics/elab/clauses/clauses.agda)
composes the checked equations for a list of constructor labels
by induction. Agda 2.8.0 with double checking and all four Ag2O
modes accepted the specification (591 definitions). The proof
assumes the branch equations. Relating them to the compiler's
recognition of a checked branch remains open, as do owners with
additional arguments.

[Measurements and depth probes](../bench/history/2026_12_14_point_chains/README.md)
