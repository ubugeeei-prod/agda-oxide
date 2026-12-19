# Let signature pattern families use the equality proof

In Equality's `Simple.Variant`, the domain of the outer family in
`Instance-poset` is already known. Its helper is checked immediately,
before the proof can determine the levels of the lifted arguments.

For an unquoted signature with no generalizable variables created
yet, leave a universe-valued helper's obligations in the signature
range. Keep the existing checks for flexible results and require
the enclosing declaration to solve every outstanding metavariable.

Agda 2.8.0 with double checking and the release checker accept the
known-domain reduction. Both reject a wrong level, an unconstrained
lift under a constant function and the same unresolved postulate.
The pinned variant passes in all four modes. The separate `Simple`
module still fails at line 284. Both controls show a higher mean CPU
time in this sample with slightly fewer instructions. The measurements
isolate the edit on `0a986c2d5` before concurrent unifier changes.

See the [control measurements](../bench/history/2026_12_20_signature_pattern_levels/README.md).
