# Retain both level lines under nested arrows

Transporting `A → A → B` at variable levels d and c needs a line for d
and another for the join of d and c before it can compute the inner
arrow. [Separate open levels](0999_open_transport_levels.md) recognized
only two bare variables. Quote checked levels whose atoms are all
external variables with empty spines. Count pending arrow binders when
quoting. Preserve the constant pair representation for two closed levels.

Bound the copied maxima and successors by the configured depth and
charge them to the existing step budget. A fixed size limit in the
trial caused an arbitrary cut-off. Keep the structural fallback for a
level that needs a bound parameter, an unresolved head or an applied
atom. Never catch exhaustion while quoting.

Agda 2.8.0 with double checking and all four agx modes accepted the
nested law, mixed closed and open levels, a successor, a shifted join
and a triple successor. All rejected each of the three missing
transports in the nested law. Removing the pending binder adjustment
and rejecting all nonempty joins separately failed the new native test.
[Control runs](../bench/history/2026_12_13_nested_arrow_levels/README.md)
measure the extra work. Can long chains share quoted level tails
across binders without retaining their source context?
