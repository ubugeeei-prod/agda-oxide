# Check the operand permutation of strictEquiv

At Cubical `f92da774`, the `boringSwap` call in
`Cubical/Functions/Embedding.agda` at line 376 passes two functions to
`strictEquiv`. In `Cubical/Reflection/StrictEquiv.agda`, the macro quotes
each function and constructs projection clauses with empty telescopes.
The four variables belong to the operand pattern. See decisions
[0686](0686_generated_projections.md) and [0858](0858_notation_patterns.md).

Use the leaf order `E g eq p` and number the leaves from the right,
following the telescope convention in `metaprograms.ml`. Rebuilding the
input uses indices `3 2 1 0`. The output uses `3 1 2 0`. Checking this
example matters because the identity permutation also passes a round trip.

[ReflectedPairs](../../agda-oxide/semantics/elab/reflection/metaprograms.agda)
proves that the exchange fixes local and outer references, commutes with
passing binders and cancels itself on bodies built from variables, pairs
and lambdas. Two dependent pair functions implement the exchange. Both
composites reduce to the identity by record eta. For each direction,
lookup at every result index agrees with lookup at the permuted source
index, including the type of the dependent final field.

Agda 2.8.0 with `--double-check --ignore-interfaces` and agx both checked
the safe specification. This covers the operand permutation. Checking the
macro's quotation and replay on the full Cubical module remains a separate
executable test. No package coverage changes follow from the proof.
