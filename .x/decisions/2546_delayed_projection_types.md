# Keep function field obligations for later projection equations

After [recovering projected fields](2544_projected_inversion_fields.md),
one of the two environments in the same inversion was still missing.
Its projection appeared only when earlier equations had been solved.
Retain a missing function field obligation during the constructor walk
even when no equation projects the field yet. Expansion still needs
the ordinary eta and projection checks. Keep the same lookahead limit.

Agda 2.8.0 accepted the aggregate import with dependency warnings.
Mint Soundness Realizability now checks all 503 definitions in all four
modes. The metas suite includes the negative example with an unobserved
second component. It and the clauses, declarations, abstraction and elab
suites passed. Mint Soundness Properties Substitutions remains blocked
at line 241 by an unresolved auxiliary telescope.

The control used 0.0125 seconds less user CPU on average. The maximum
resident size grew by 16,384 bytes. Other simultaneous checks limit
the precision of the timing comparison.

See the [control measurements](../bench/history/2026_12_18_delayed_projection_types/README.md).
