# Recover the fields of a do binder after selecting bind

When collecting instance candidates for the next explicit argument,
a do binder can still have an unknown type. The bind operation can
already be fixed while the equality for its payload is still queued.

In cubical mode, retry those equations once when collection blocks.
Only collect again after solving a metavariable. Keep all existing
checks for instance fields and agreement on the binder constructor.

Agda 2.8.0 and the new checker accept the reduced Box continuation
and reject the wrong payload. The old checker reported a nonfunction.
Cubical Mini's `Meta.Reflection.Subst` now passes in all four modes.
The substitution control averaged 2.5 ms more user CPU.

See the [control measurements](../bench/history/2026_12_19_bind_payload_fields/README.md).
