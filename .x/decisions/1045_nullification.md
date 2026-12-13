# Check nullification and its eliminator

Four checks blocked HITs.Nullification.Properties in upstream Cubical
f92da774.

1. In isNull≡, the domain of the last binder of `λ p _ i → p i`
   depends on a later operand. Use the existing deferred lambda
   check after an ordinary function binder as well as after a path.
   Only one unannotated explicit binder can wait here.
2. The recursor calls itself on `p s i` where p is a field returning
   a path with variable endpoints. Agda's compareTerm' treats a
   variable followed by Apply and IApply as the variable (see
   Agda.Termination.TermCheck and Agda.Syntax.Internal.Elim).
   Retain its head for a direct application of an unrefined variable.
   Inspect the argument s separately for recursive calls. Only an
   actual constructor split gives strict descent.
3. The eliminator passes the same field through local functions.
   Follow Agda's setMasks and use the path telescope when finding
   the target of an argument type. An interval itself contributes
   no descent. Keep non-data targets masked under without-K.
4. The map from Localize specializes the indexing function to a
   constant. At a direct split, a square corner previously checked
   at declaration time can now apply a fresh field to a nullary
   constructor. Keep checking every face, including at the original
   varying argument.

[Reduced cases, upstream results and cost](../bench/history/2026_12_13_nullification/README.md)
cover the four changes. More general computed corners remain open.
