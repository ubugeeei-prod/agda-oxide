# Infer implicit universes across record fields

In TypeTopology's Locales.Point.Definition, the predicate field omits
the universe of the truth values. The record's universe gives an upper
bound. The next field supplies the particular universe. The earlier
[dependent pair rule](2336_record_pair_family.md) required a postponed
equation before looking for open metavariables. A bound need not produce
such an equation.

Scan the field's own range for unsolved, unfrozen metavariables regardless
of the equation queue. Charge each visit. The ranges are disjoint and
the scan stops after the first open field. Keep solving at each field,
require all solutions at telescope completion and check each field
universe before publishing the constructor and projections.

Agda 2.8.0 with --double-check and the native tests accept the reduced
two-field record and reject an unconstrained level when the second field
is removed. Locales.Point.Definition now checks 272 definitions in all
four modes. Agda accepts that package input in ordinary mode. Its extra
--double-check pass fails in Naturals.Order on variable generalization.
See the [control measurements](../bench/history/2026_12_18_field_levels/README.md).
