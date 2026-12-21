# Check erased captures after function clause inversion

A stuck function family may reduce to a function whose domain mentions
an erased variable inside an erased argument. The ordinary inversion
probe excludes that variable from both temporary type holes and can
miss the unique function clause.

If that probe fails at runtime with erasure enabled and erased locals
in scope, try the full context for the two temporary holes. Roll back
the probe. Only replay a nullary choice. Before committing it, require
the replayed family to expose a Pi and the existing erasure checker to
accept that Pi. A waiting check, a quantity error or a nonfunction
leaves the choice uncommitted. Keep the original predecessor path.

Agda 2.8 accepts the boxed example with erased parameters and rejects
the unrestricted variant and a written nonfunction choice. Broadening
both probe holes alone incorrectly accepted the unrestricted variant.
The replay check restores both rejections. Equality's `Erased/Level-1`
advances from 2138:48 to the record pattern at 2390:31. It is still
outside the coverage count.

See the [control measurements](../bench/history/2026_12_21_erased_function_clause/README.md).
