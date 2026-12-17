# Skip ordinary interval arguments when looking for a path endpoint

Decision 2369 lets a stuck call select an endpoint when a path coordinate
has been supplied. In Cubical.HITs.Join.Properties, the field helper for
`snd (join→GaneaFib (push a b i))` was stuck before its last path argument.
It had twelve supplied arguments, including two occurrences of i0, and
twelve leading Pi binders in its type. Instantiating the field type
evaluated a projection of the same record. That re-entered the same
helper until depth 20,000 with 99,911,509 steps still available.

Skip the syntactic Pi prefix and the corresponding ordinary arguments
before deciding whether any visible point warrants opening the type.
Substitution under a Pi preserves that binder. At the first unknown
codomain any remaining endpoint still triggers the original walk from
the beginning, with the original values. The walk checks the actual path
coordinates. Copattern exclusions and rewrite fallback are unchanged.

The evaluator test failed before this change. A dependent pair on a
circle reproduced the depth failure with both correct and incorrect
boundaries. All seven small probes now agree with Agda 2.8.0 in all four
modes, including two endpoint errors. The positive example takes 249
steps and returns Resource at 248. The colocated Agda model proves
that a negative candidate test rules out selection for any remaining
binder sequence. It does not prove the implementation of substitution.

[Package and control measurements](../bench/history/2026_12_17_ordinary_interval_arguments/README.md)
cover the original module and two already accepted controls.
