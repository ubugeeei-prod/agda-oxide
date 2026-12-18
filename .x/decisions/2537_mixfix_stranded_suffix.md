# Check for a stranded prefix delimiter after continuing an application

With both ⟦_⟧ and ⟦_⟧_↘_ in scope, reading the closed form in
`⟦ a ⟧ b + c ↘ d` leaves an infix first. Only after the infix does
the unconsumed delimiter expose the longer notation. Move the existing
prefix retry check past that continuation. Preserve the stop delimiter,
precedence floor, memoized outcomes and shared step budget.

The delimiter tests check the inner infix and the ordinary closed reading
when the delimiter is absent. Agda and agda-oxide agree on a reduced
example. The pinned STLCSubst.Semantics.Rules now checks with 1,035
definitions in all four modes.

See the [control measurements](../bench/history/2026_12_18_mixfix_stranded_suffix/README.md).
