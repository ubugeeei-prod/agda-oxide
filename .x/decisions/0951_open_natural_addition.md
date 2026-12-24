# Suspend literal prefixes of open natural sums

The [System.Clock witness](../bench/history/2026_12_13_package_coverage_81e9a119/README.md#systemclock)
forces a sum with an open second argument. Eager evaluation of a billion
successors exceeded the depth limit before subtraction could block.

Keep the original saturated application in a `VDef` when the first
argument exceeds 64, the second is a rigid variable with its eliminations,
and the verified `NATPLUS` tree first splits on slot zero. The small
cutoff keeps short normal forms unchanged. This excludes addition
[defined on the right](0515_natural_arithmetic_equations.md), missing
trees, rewritten heads and flexible tails. Two numerals still take the
ordinary checked arithmetic path.

Forcing charges a step and exposes a single successor. Quotation and
renaming can retain the application. Substitution of a concrete tail
therefore permits literal evaluation on the next pass. During conversion
cancel equal prefixes and compare the complete tails, preserving the
typed argument comparison. Different prefix lengths leave a successor
against a rigid head. A closed numeral also cannot end in a rigid head.
The two implications in `eval.agda` specify equal-prefix cancellation.
Agda 2.8.0 double-checked them and agx checked the file.

All four modes check the original witness and System.Clock. Test.Golden
now reports an unresolved Coercible instance at System.FilePath.Posix
line 110. No resource limits changed. Other presentations of addition
and tails that can still compute stay on the existing evaluator.

A prefix of at most 64 keeps its constructor form. It used to take one call
for each successor. `Definition.Typed.Consequences.Admissible.List` in
graded-type-theory runs a type checker for de Bruijn terms and made 15.2
million calls this way, out of a budget of 100 million steps. Build those
successors in one call instead
([measurement](../bench/history/2026_12_25_open_sums/README.md)).

[Differential controls and costs](../bench/history/2026_12_13_open_natural_addition/README.md)
