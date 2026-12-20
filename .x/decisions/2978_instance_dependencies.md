# 2978. Avoid expanding closed proof terms during instance retries

Closing a local clause signature can expand an earlier proof many
times. Use let readback on the binder outside face and line reading.
When scheduling instance retries, look for the metas that can wake
a postponed equation. A completed definition with a stable earlier
prefix cannot acquire a new dependency through a closed argument.

Require unique inference, no active solution trail, no capture or
rewriting and a bounded check that the earlier metas are solved or
frozen. Fall back to full readback on an uncertain argument or when
the probe budget runs out. Preserve ordinary enumeration for other
callers. No equation is considered solved by this scan.

Test rollback, hidden and unused arguments, later definitions, a
low step budget, scope errors, wrong indices and unresolved goals.
Does lossy inference need different conditions for the same scan? See the
[measurements](../bench/history/2026_12_21_instance_dependencies/README.md).
