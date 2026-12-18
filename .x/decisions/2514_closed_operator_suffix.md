# Retry prefix forms after a stranded delimiter

In STLCSubst a closed bracket application and a longer prefix
operator share their first two parts. Reading `⟦ σ ⟧ ρ` as an
application leaves `≈⟦` without an operator that can consume it.

Use the existing suffix check from same-level prefixes for a closed
application as well. An enclosing delimiter or a possible infix still
takes precedence. Charge each inspected candidate against the parser
budget. Tests cover the longer prefix, the short application, an
enclosing delimiter and a missing ending. The reduced record module
agrees with Agda 2.8.0 with double checking. STLCSubst/Semantics/PER
now checks all 232 definitions.

See the [control measurements](../bench/history/2026_12_18_closed_operator_suffix/README.md).
