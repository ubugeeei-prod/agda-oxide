# Resolve competing infix levels by parsing the full application

In the pinned `Algebra.Properties.DistributiveLattice`, line 40 contains
`x ≈ y ⇔ (x ≈′ y)`. The relation and function bundles offer two meanings
of `⇔`. The level-4 one cannot follow the non-associative level-4
`≈` without parentheses. The level-3 one parses the entire application.

Keep the two scope entries when opening two global definitions creates
a conflict. This retains the actual fixities, including explicit overrides
on renaming. For a single unqualified infix conflict in an expression,
try both complete parses under the normal resolver limits. Require one
successful parse. Reuse its tokens for ordinary resolution and ambiguity
checks. No type checking chooses between readings, and resource failures
propagate. The selected definition belongs to the specific combined
entry and source token. Conflicting decisions for the same occurrence
fail. Scanning the source's pairs charges checker steps.

Keep rejecting multiple conflicts in one flat sequence, ambiguous pairs,
patterns, unsupported mixfix forms and conflicts with more candidates.
Scope entries copied into other contexts cannot reuse a decision by
spelling alone.

Agda 2.8.0 and agx agree on both opening orders, opposite choices at
two occurrences, an explicit renamed fixity, a wrong result equality,
and ambiguity with or without parenthesized operands. The safe
`InfixChoice` proof computes the selected result after renaming.
The standard library root at `2a5a0dec0` now checks 97 definitions.
Lattice, Algebra.Module and its Biased structures still pass.

[Paired qualified operator checks](../bench/history/2026_12_12_infix_parse_choice/README.md)
