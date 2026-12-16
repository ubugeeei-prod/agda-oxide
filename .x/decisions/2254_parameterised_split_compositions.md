# Compose a split into a parameterised datatype with comp

Cubical's `Homotopy.MayerVietorisCofiber` had passed since 2026-12-13.
It failed after `38a0a7d9f` ("compose suspension maps and transport
edges on covered faces"). Its parent still accepts the module. In
`fwdBwd (merid a i)`, the left side is `fill (λ _ → Susp (X .fst)) …`
at i1. That commit made its constant-line transport of `merid a i`
compute. The right side `fwd (bwd (merid a i))` applies
`fwd : Cone wedgeToPushout → Susp (X .fst)` to an hcomp. It stayed
stuck because the split case composed images only into a datatype
without parameters, or into the same suspension.

Agda 2.8.0 generates the hcomp clause in `createMissingHCompClause`
(`TypeChecking/Coverage/Cubical.hs`) as

```text
f (hcomp φ u u₀) = comp (λ i → B[hfill φ u u₀ i]) (λ i o → f (u i o)) (f u₀)
```

For a codomain that does not depend on the argument, `comp` unfolds to
an hcomp whose walls and base are transported along the constant line
`λ _ → B`. For a parameterised `B`, Agda does not reduce such a transport
of a neutral value. The previous split already built exactly this term
for a suspension into itself.
[`Eval_faces.split_composition`](../../agda-oxide/semantics/core/eval/eval_faces.ml)
now builds it for every other defined datatype without indices that is
neither a record nor sealed
([`Eval_paths.plain_data`](../../agda-oxide/semantics/core/eval/eval_paths.ml)).
A split into the same HIT keeps the suspension restriction.

The [source case](../../agda-oxide/semantics/elab/driver/elab_kan_primitives_test.ml)
reduces the shape of `fwdBwd` to a cone over a suspension and was
checked with Agda 2.8.0 using `--no-default-libraries`. Agda and the new
checker accept the comp with the cone's edge, and both reject the wrong
point and the transport-free hcomp. The previous build rejected the
accepted case.

All 823 recorded Cubical `f92da774` modules check with this change.
`MayerVietorisCofiber` is among them again.
