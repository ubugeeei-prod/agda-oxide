# Keep let variables out of reflected names

Agda 2.8.0 rejects both `let x = 1 in quote x` and
`let x = 1; y = quote x in y` with `CannotQuote.Expression`.
At `8afeb129`, lifting these bindings to private functions made their
names look like definitions to `quote`. A check at the end of the
block would miss the second example.

Register each completed binding by its own global identifier before
checking the next binding. For a record pattern, register the names
it introduced and leave the anonymous helper alone. The right-hand
side still sees the previous definition under the same spelling.
This follows the [sequential scope rule](0319_scope_sequential_let_bindings.md).
Functions introduced by `where` and names from a module opened inside
the let retain their identity.

Track whether a binding has a simple body or requires pattern matching.
Both represent variables for name quotation. Only a simple one is
transparent during [termination checking](0550_termination_through_constructors_and_lets.md).
A typed function matching a record still cannot justify a recursive call
on `first (suc n , n)` from the clause for `suc n`. Both builds also
conservatively reject a call on `first (n , n)` that Agda accepts.

All four agx evaluators agreed with safe Agda with double checking on
eight accepted and seventeen rejected probes. Sixteen of the rejected
probes previously passed. The safe example in `heads.agda` checks the
identity of the name quoted before shadowing. The six targeted native
suites passed 182 named cases including differential checks. This
decision covers name quotation. Substituting let values in reflected
terms is a separate operation.

[Paired checks](../bench/history/2026_12_13_let_quotation/README.md)
