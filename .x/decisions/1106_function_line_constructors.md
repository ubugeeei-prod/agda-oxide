# Check a function argument after a path coordinate

Cubical.HITs.Colimit.Base eliminates a path between functions by
applying it to a value. For an unindexed constructor, support a single
ordinary explicit, relevant, non-erased field after the interval when
its function type is constant along the path. Require saturated
constructor endpoints applied to the same argument. Expose the path
family for positivity even if it has a name.

Open the coordinate before the argument in a clause. Carry both into
the split and evaluate each face at the argument. Dependent families
and arbitrary trailing telescopes are outside this rule.

Agda 2.8.0 with safe double checking and all four Ag2O evaluators
agreed on the positive case and four rejections covering the two faces,
argument preservation and a negative occurrence in a named family.
[The upstream base and cost controls](../bench/history/2026_12_13_colimits/README.md)
leave a separate endpoint mismatch in Examples.
