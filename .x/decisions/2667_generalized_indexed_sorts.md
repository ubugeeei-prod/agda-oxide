# Read a generalized indexed family's declared sort

Agda accepts generalizable variables of type Fin n or Vec A n with
warnings treated as errors. Checking the declaration can create metas
for its dependencies even though the datatype fixes the result sort.

## Decision

For a completed indexed datatype, require one in-scope variable per
parameter and index. Walk its checked telescope and application in
parallel. Accept a final universe at zero or a level variable whose
actual argument names a generalized Level binder. Use the reversed
arguments to interpret the de Bruijn index after the last binder.
Leave ordinary declaration completion and unsolved-meta checks intact.

## Evidence and open cases

Agda 2.8.0 and the checker accept the indexed declarations in the
executable test. Both reject an arbitrary index equated to zero and
a bare unknown variable type under -Werror. The [package replay](../bench/history/2026_12_19_cubical_mini_indexed_paths/README.md)
covers erased indices and universe-polymorphic vectors. This check does
not decide the sort of a computed type family or a level join.
