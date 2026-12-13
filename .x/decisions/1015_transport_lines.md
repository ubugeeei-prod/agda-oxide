# Compare the family of a stuck transport before expanding it

Algebra.AbGroup.Base repeatedly projects transports whose families
contain large repeated subterms. Opening both sides recursively can
exhaust the checker budget even when the same line occurs on both sides.

For the cached and native evaluators, try syntactic equality at the
family position of a saturated transport. Keep ordinary comparison for
the level, face and base, in spine order. Match projection indices as
in spine conversion. Exclude operand capture and active rewrite rules.

Compare bodies directly only under matching lists of bare rigid
variables. After two projections, also try reading both closures at
the same fresh point in the current solution state. Neither syntax
mismatch nor a cache miss establishes inequality. Fall back to ordinary
conversion, which can still solve metavariables.

Bound syntax recursion by the remaining depth and 256. Charge the
checker budget and stop probing large syntax after 8,388,608 ticks.
After 4,096 ticks a local table can retain at most 8,192 buckets of
eight successful pairs. A hit requires both object identities. Discard
the table with the comparison so rollback cannot reuse a result.
Tests cover unequal environments, modalities, operands, rollback,
rewriting, capture and step exhaustion.

[Measurements](../bench/history/2026_12_13_transport_lines/README.md)
show that this clears the step limit on Base. Reducing its wall time
and peak memory remains open.
