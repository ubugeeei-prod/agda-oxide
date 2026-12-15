# Teach instance arguments through involutions

The foundations lessons introduce implicit arguments and records. Append
[lesson 9](../../web/playground/examples/01_foundations/recursive_instances.agda)
to show how instance search can supply a record containing both an
operation and a proof. Existing lesson numbers stay unchanged.

Boolean negation and the identity function both undo themselves. Register
negation as the instance and pass identity explicitly for one call. The
list instance uses the element operation to transform a list and the
element proof to establish its law by induction. A grid with an empty row
exercises two levels of instance search. The same search supplies a proof
for every grid.

Agda 2.8.0 accepted the safe module with `--no-libraries`. Ag2O accepted
it in all four evaluator modes within the playground's 1,000,000-step
budget. Both checkers rejected three changes in separate copies.
Removing the list instance left the grid without an implementation.
Dropping the explicit override changed its result. Making negation
constant broke the involution proof.

JavaScript and Wasm matched the evaluator on both calls to negation, the
identity override, the grid and its flipped value. No Wasm call trapped.
The native example checks, the catalogue tests and the desktop and mobile
playground browser tests passed.
