# Compare shared parameters used by either copattern

Agda 2.8.0 infers the inequality witness in UnorderedPair.Base at
line 44. Its meta trace assigns the enclosing witness. The generated
helper for the embedding's function ignores this argument, but the
helper for the proof uses it. Treating those two clauses independently
lost the constraint before the surrounding comparison could solve it.

After both clauses have been checked, link ordinary field helpers to
their existing binary eta record plan. Require the original case trees
of the owner and both helpers, visible definitions and a visible record.
For the shared prefix intersect the two sets of unused arguments.
Keep the selected field's remaining arguments separate. Inspect one
sibling directly to avoid recursion. Leave other call plans intact.

[Tests](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml) check
inference from the other field, disagreement, an unused parameter and
one passed through an ignoring alias. The last two must still leave a
hole unsolved. All four modes and safe upstream double checking also
agree when reversing the field order or using a local definition.

[Measurements and library checks](../bench/history/2026_12_13_iterative_pairs/README.md)
cover the change. Extending this evidence to larger records and
specialized field plans remains open.
