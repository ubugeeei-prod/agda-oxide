# Preserve closing bars around nested applications

The prefix retry from decision 2514 also rejected a closing bar left
for an enclosing absolute value. CI at `0ba11d780` failed on both
architectures in Data/Integer/Properties.agda at 1364:56. Replaying
the release builds before and after `14e7e6630` reproduced the change.

Require a competing prefix with the stranded spelling in a later
position. A shared first part alone is insufficient. Charge for every
candidate and inspected part. The nested product now agrees with Agda
2.8.0 with double checking, including when a one-part prefix shares
the bar. The release checker accepts Data/Integer/Properties,
Data/Rational/Properties, Data/Rational/Solver, Data/Rational/Unnormalised
and STLCSubst/Semantics/PER.

See the [control measurements](../bench/history/2026_12_18_nested_closing_bars/README.md).
