# Refine a relation pulled back along one map

TypeTopology's `UF/SIP-Examples.lagda` matches reflexivity against an
equation between `X.structure.hom` and `λ x y → Y.structure.hom (F x) (F y)`.
The carrier of `X` can occur in the type of `F`. The solution cannot
depend on the field being solved, directly or through other local types.

Extend [nested eta refinement](2112_nested_eta_constructors.md) to this
shape in either orientation. Check both projections, the two explicit
binders and the repeated map. At each fresh argument, compare the map's
domain to the expected input and its codomain to the source relation's
input. Instantiate both telescopes before comparing the remaining types.
Retain the scope, relevance, quantity and cycle checks. Other lambdas
still need an independent justification.

The tag remains free in the inner record. Supplying just the carrier to
a new typed argument leaves the witness at 1616:20 unsolved. For two
eta pairs with the exact surviving projections, pass both the carrier
and the tag. The typed obligation retains the complete spine. Existing
metas and generalized arguments keep their usual arity. The
[context test](../../agda-oxide/semantics/elab/scope/context_test.ml)
checks both fresh and reconstructed applications.

The [colocated proof](../../agda-oxide/semantics/elab/constraints/index_fields.agda)
shows that the reconstructed record and inferred witness compute at
reflexivity. Agda 2.8.0 with `--no-libraries --double-check` and the four
Ag2O modes check the proof and agree on eleven reduced examples. Both
orientations pass. Changing the tag, swapping the arguments, removing
eta from either record and using a cyclic relation all fail.

An erased tag can solve an erased argument. Both checkers reject an
explicit or inferred run-time use and an erased carrier used in a
relevant structure. For the inferred use Agda reports a blocked
constraint and unsolved metas. Ag2O reports the erased projection in
the proposed solution. Erasing the carrier produces a modality error
on the record in Agda and a variable-use error in Ag2O.

[Four original modules and an equal-output comparison](../bench/history/2026_12_16_reindexed_relations/README.md)
cover this case. Whether distinct maps for the two arguments can be
supported without broader dependency analysis remains open.
