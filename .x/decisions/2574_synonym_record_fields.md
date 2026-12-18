# Apply named fields of a record synonym in constructor order

Equality's Queue.Simple supplies the erased invariant of a queue through
a record pattern synonym. The parser marks each named field as explicit
to distinguish record syntax from positional constructor arguments.
Reusing that marker in a term applied a third visible argument to a
completed queue.

When one constructor is known, use the same field alignment as a record
pattern. Read the visibility from each constructor binder and check each
supplied value in telescope order. This also handles a dependent proof
written before its premises. Leave positional applications and constructor
disambiguation unchanged. Resolving ambiguous record syntax before
alignment remains open.

Agda 2.8.0 and the release checker accept the reordered proof and reject
reflexivity at unequal indices. All eleven synonym term tests passed.
See the [queue checks and controls](../bench/history/2026_12_19_equality_queue_simple/README.md).
