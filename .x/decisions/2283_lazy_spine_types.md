# 2283. Read the type of a neutral application lazily

Settling an obligation in Cubical GroupPath reads the type of each
solution. `Session.type_of` instantiates the head's function type
with one argument at a time and applies the head to each argument.
The evaluator is strict, so every instantiation also evaluates the
next domain, and every application unfolds the head again. For the
solution `PathP (λ i → GroupHom (uaGroup eG i) …) ϕ ψ` that means
evaluating `A i0` and `A i1`, which open the structure identity
principle behind `uaGroup`, only to read the sort `Type ℓ`.

`Session.spine_type` now reads only what it returns. When another
argument follows, a codomain that is syntactically a function type
becomes the next closure directly, as `Eval.instantiate` would build
it, without evaluating the domain. Arguments not yet applied to the
head wait, newest first, until a projection needs the head. Other
types still use `Eval.instantiate`. A type that only reduces to a
function type is unchanged.

The [Agda model](../../agda-oxide/semantics/elab/scope/session.agda)
proves that applying the waiting arguments gives the eagerly built head,
and that the direct closure is the codomain that instantiation exposes.
A session test reads solution types through applications, a projection
and an application after a projection, and rejects a mismatched field
type. The exact boundary of the Relay example in
`metas_projection_solutions_test.ml` falls by one step, to 3,091, in
all four evaluation modes.

[Measurements](../bench/history/2026_12_16_lazy_spine_types/README.md)
show GroupPath's own work falling from 90.2 to 82.8 million steps,
mostly in `pre-PathPGroupHom`, `PathPGroupHomₗ` and `PathPGroupHomᵣ`.
After [path eliminators](2281_path_eliminators.md) keep those solution
types folded, the saving is 0.49 million of 39.9 million steps.
The 825 accepted Cubical modules give identical reports. Most of the
remaining cost of these definitions is strict evaluation of the
structure identity principle in unification and obligation checks.
Lazy call results ([1353](1353_operand_type.md), stage 4) would let
conversion compare retained calls without computing their values.
