# 1903. Register reflected instance signatures

In [the pinned unquoter](../fixtures/git/agda/src/full/Agda/TypeChecking/Unquote.hs#L996-L1010),
declareDef and declarePostulate register an instance after installing its
checked type. Use the ordinary instance registry at that point with the
original context depth. Keep the existing name reservation, safe-mode
postulate check, definition obligations, and visibility lookup.

In four evaluator modes and Agda 2.8.0 with double checking, a generated
instance returns seven and a generated postulate can be resolved. Reject
a visible declaration used as an instance, a proof equating seven with
eight, a missing definition and a safe-mode postulate. The 63 metaprogram
and 94 instance cases passed, including differential tests.
[Ordinary declaration measurements](../bench/history/2026_12_15_reflected_instances/README.md)
retain both timing and instruction observations.

The first deriveQuotable in Agda Prelude now reaches getType, where the
tactic still cannot inspect the returned reflection. No new package path
is claimed for this step.
