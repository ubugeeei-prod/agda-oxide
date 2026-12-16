# 2194. Check the argument before selecting a function action

[Cubical Mini's erased isomorphism composition](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Isomorphism.agda#L98-L102)
applies a local function to a path with `f′ # (s # g′ x)`.
The ordinary point action and the incoherent path action both use
the unrestricted modality. The modality exposes the next binder in
`MPi m Arg …`. Resolving the whole instance at that point discarded
the path action and forced a point domain before seeing the path.

For a blocked cubical application with a checked local function as
the preceding operand, try the [shared index](2156_common_instance_index.md)
before resolving evidence. Require an explicit function domain and
an unnamed explicit next operand. Charge the context lookup to the
work budget. Keep direct blocker lookup first. Only a constructor
shared by the existing rollback trials can escape. The evidence
obligation remains pending. Search must still verify the operand,
the resulting type and the choice of witness. If sharing fails,
ordinary lookup and its waiting fallback remain available.

Trying this for arbitrary preceding expressions rejected the
previously accepted `Foundations/HLevel/Base.agda` at 29:5. There
the preceding application itself needs constraints from the class.
Whether more complex operands can be identified as sufficiently
determined without committing their hidden arguments remains open.

[Fixture, reduced controls and timings](../bench/history/2026_12_16_local_path_actions/README.md)
