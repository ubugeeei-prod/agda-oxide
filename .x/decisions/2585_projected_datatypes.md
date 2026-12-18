# Recover datatype heads behind projected notation

Cubical Mini defines its zero h-level with a dependent pair. The
pair notation projects a method out of an instance. Its unknown
result head prevented the ordinary comparison of two h-level calls
when one was blocked on the index. This left the instances at
Foundations.HLevel.Closure line 233 without known carriers.

Extend the [projected numeral check](1020_remainder.md) to recognize
a visible datatype returned by an applied method. Inspect at most
one alias and 16 binders. Evaluate with fresh neutral variables,
outside operand capture and rewriting. Retain only the datatype
identifier. Constructor and literal recognition still requires
the original numeral shape. Leave unresolved methods unknown.

Agda 2.8.0 and the checker inferred the two witnesses in the reduced
pair example and rejected removing one. The 350 unification, 140
metavariable, 127 instance and 152 expression cases passed, along
with the level differential. The fixture now reaches line 265.
See the [controls](../bench/history/2026_12_19_projected_datatypes/README.md).
