# Let nested quantifiers determine an outer result universe

In a generalized vector eliminator, the class goal under n can have a
result `Set (?u A P)` while its argument still depends on n. The
next quantifier determines the missing level. Treating every postponed
comparison as a mismatch discards the only applicable candidate.

Use ordinary instance trials when a universe argument has an unfrozen
level metavariable applied to fewer arguments than the current depth.
Keep frozen level variables rigid. A candidate still has to satisfy
the original equations and supply all premises before the declaration
can finish. This does not supply a default universe.

Agda 2.8.0 accepts the nested quantifier in the new test and rejects
the use of zero in place of the variable index. The previous checker
rejected the valid case during instance search. [Measurements and
replays](../bench/history/2026_12_19_outer_quantifier_levels/README.md)
include the two vector representations. The separate composition
ambiguity in Data.Id.Properties remains open.
