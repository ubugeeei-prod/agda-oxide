# 2216. Distinguish bound inputs from captured erased variables

In Equality's `Bijection.implicit-Πᴱ↔Πᴱ`, checking `refl` against a
pointwise inverse law infers a type argument of the form
`(@0 x : A) → B x`. The quantity check for that solution saw `x` in
the codomain and treated it like an erased variable from the enclosing
function.

Follow Agda's occurs check for a dependent function type. Check the
domain at the binder's quantity. For the recursive codomain check, put
the fresh bound variable in scope as usable inside its own type.
Only this temporary context entry changes. The inferred type retains
its quantity. The surrounding context, the checks on erased definitions
and the separate check for lambda bodies remain intact.

With `--erasure`, Agda 2.8.0 under `--no-libraries --double-check` and
Ag2O agree on ten reductions. Both accept explicit and hidden erased
binders, dependencies under another erased or ordinary binder, an
ordinary dependent function and an erased domain using an erased
definition. Both reject a captured erased local directly or under a
second binder, an erased global codomain and an erased global family.

[Fixture verification and control](../bench/history/2026_12_16_bound_erased_inputs/README.md)
