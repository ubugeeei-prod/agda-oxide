# Keep variable arguments of rigid index domains

During a constructor split, normalizing the quotient type in
Ordinals.CumulativeHierarchy-Addendum exhausts the budget. The
domain is an alias applied to seven variables whose image is a
rigid family applied to a derived structure.

Refresh such a domain through the checked call and the current
environment. When following dependencies through types, keep every
argument of the alias, even an unused one, and require that all
precede the slot. This conservatively overestimates dependencies.
Limit inspection to 32 plain variable arguments. Keep the original
path for sized types, erasure, faces, sealed calls, rewriting and
operand capture.

Agda 2.8.0 accepted equality inversion in the small tree family. It
rejected an unrelated endpoint and eliminating a reflexive equation
without K. All four modes agree. Reference mode previously exhausted
48,000 steps on inversion and now passes at 32,000. The next
comparison of quotient elements still needs investigation.

See the [control measurements](../bench/history/2026_12_22_rigid_index_domains/README.md).
