# Preserve arguments across closed tactic aliases

A tactic can receive its arguments from more than one closed
definition. The [single prefix check](3509_partial_tactic_aliases.md)
lost both the fixed operands and the call-site operand after an
intermediate alias.

Follow up to eight closed bodies with no rewrite rules or builtins.
Each application consumes a binder and one evaluated argument.
Require the entire chain to reach the actual target and its final
hole binder before remembering any syntax. Record the caller's terms
in its lexical environment and every fixed prefix in the empty
environment, starting at the outer alias. Charge each hop and retain
ordinary evaluation if the chain is too deep or fails to align.

The regression tags the expression `id 4` as 1 and the literal `4`
as 2. Agda 2.8.0 with double checking and all four release evaluators
agree on 121 and reject 211. The simpler pair of aliases gives 12
and rejects 22. Both were withheld before. The pinned Propositional
file still stops at 160:18. No file is credited.

In a separate boundary probe with extra plain renamings, Agda
accepted both eight and nine aliases. The release candidate accepted
eight in all modes. Nine took the fallback and withheld the quotation.
Can plain renamings avoid using a prefix slot?

See the [control measurements](../bench/history/2026_12_22_closed_tactic_prefixes/README.md).
