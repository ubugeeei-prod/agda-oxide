# 2882. Compare unused parameters of lazy copatterns

At ComparisonLemma line 271 the two RightKan diagrams differ in the
functor T. Their category has no eta rule. None of its eight fields or
their dependent types observe T. Comparing all arguments of this stuck
copattern rejected two definitionally equal sources.

Extend the [binary field analysis](2832_recursive_pair_captures.md)
to a visible block of at most sixteen installed fields under a plain
binder prefix. Check the owner's telescope too. Remove slots observed
by any field, including calls that permute parameters, and use only a
fixed point reached in four rounds. Hidden, pending, rewritten and
larger groups keep the conservative comparison.

The [Agda example](../../agda-oxide/semantics/core/unify/unify_variance.agda)
exercises a dependent law. Native tests distinguish an observed
parameter, permuted forwarding and missing or sealed evidence. Repeated
analysis in Extension is costly. Can exact argument agreement
avoid rescanning every field? See the
[measurements](../bench/history/2026_12_20_cubical_sheaf_comparison/README.md).
