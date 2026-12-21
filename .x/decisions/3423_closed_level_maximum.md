# Solve a level maximum below a larger numeral

Equality's families of equivalence classes leave one level equation
at the call to lower-extensionality on line 288. The expected level
is two and the argument level is the maximum of one and a hole.

For a maximum with a single flexible atom and a closed numeral on
the other side, discard the constant on the maximum side when it is
strictly smaller than the numeral. Only the shifted atom can supply
that value. Reuse ordinary offset subtraction and the existing
scope, occurrence and pattern checks. If the constant equals the
numeral it can mask smaller solutions, so leave the bound alone.

The regression covers both equation orientations, a shifted atom,
and a delayed solution below an equal bound. For a family F indexed
by Level and a postulate f of type `∀ {a} → F (one ⊔ a)`, Agda
2.8.0 and the updated checker accept f at `F two` and report an
unsolved meta at `F one`. Both accept the shifted version from
`F (two ⊔ lsuc a)` to `F three`. The old checker left the first
case unsolved.

The package check proceeds beyond the previous diagnostic and
exhausts its budget. Keep the file out of the coverage count.

See the [control measurements](../bench/history/2026_12_21_closed_level_maximum/README.md).
