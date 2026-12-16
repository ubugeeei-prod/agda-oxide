# Retain a pending mixfix head around an unmatched notation part

In `Tactic.Rewrite`, the pattern variable `is` in
`⟪[ is ]⟫ eq ≈: t` also ends the imported name `Reveal_·_is_`.
Ordinary operator resolution stops at that delimiter. The existing
constructor grammar drops the delimiters of the macro itself.

After both readings fail, retry one unqualified raw application. Collect
the written identifiers once. Allow a part to bind a variable only if
all its candidate operators are ordinary globals with no opening part
in that set. Keep pending definitions, fields, conflicting fixities,
constructors and pattern synonyms reserved. Charge the scans to the
step budget and let the existing mixfix resolver enforce its bounds.
Require the result to define a waiting signature. Its arguments and
body still undergo the usual pattern and type checks.

A broader retry would also reinterpret a complete binary operator such
as `_eq_`. Upstream Agda can then find two readings on the right-hand
side of `rwBy (_∈ᵇ ⟦_⟧ is) eq t`. Keep that case rejected here, even
though this conservative rule can still reject valid clauses binding
the sole part of a binary operator.

[Checks and measurements](../bench/history/2026_12_16_mixfix_pattern_binders/README.md)
cover the original module, constructor patterns and competing readings.
