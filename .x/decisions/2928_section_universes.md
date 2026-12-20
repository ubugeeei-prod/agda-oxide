# 2928. Infer a section universe from its join and two record endpoints

Transport in Ordinals.AdditionProperties leaves a join under a
section binder and two endpoint equations outside that binder.
In lossy inference, after the regular retries, use a rigid level only
when both endpoints require it at distinct origins. Inspect at most
128 candidates under a context of at most 32 slots. Only expose solved
aliases of this declaration applied to the exact outer context.

A surrounding module may still have settled parameter ranges.
Check those with the existing bounded scan before attempting this rule.
Keep the previous level-pair rule restricted to completed declarations.
Commit the two assignments together only after conversion independently
checks the original join and both endpoints. Preserve all final checks.

Agda double checks the two reduced examples. A wrong level, an absent
endpoint constraint and exhausted fuel remain distinct negative cases.
Lint and 1,407 focused cases passed. How many importers also fit within
the existing resource budget? See the
[measurements](../bench/history/2026_12_21_section_universes/README.md).
