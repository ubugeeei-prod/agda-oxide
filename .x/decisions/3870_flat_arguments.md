# Check flat arguments under `--cohesion`

`--cohesion` adds the attribute `@♭` (or `@flat`) to the domain of a function. A
flat argument may only mention variables that are flat themselves. Agda-unimath's
modules on modal type theory need it, and agx refused the option.

Agda implements it as a modality that a context is divided by. agx records the
position instead. `Context.flat_from` is the first slot that a flat argument binds
itself, and an older slot must be flat to be used. Metavariables created there
have the other slots out of scope, so a solution obeys the same rule. A postponed
check carries its context and therefore its position.

- The flat mark is part of a function type. `@♭ A → B` and `A → B` are different.
- A match on a flat argument needs `--flat-split`. The variables it binds are
  flat.
- An index equation can solve a flat variable only when it is flat too: it
  compares arguments of a flat binder, or fields of a flat argument.
- A definition of an enclosing module cannot be used where one of the module's
  parameters cannot.

`Agda.Builtin.*` stays as it is, and imports follow the option as in Agda.

[`context_cohesion.agda`](../../agda-oxide/semantics/elab/scope/context_cohesion.agda)
proves for a language of applications that substitution keeps the rule. It is a
specification and does not refine the OxCaml code.

Not supported, and refused:

- `@♭` on declarations, fields and `variable`s;
- a match on a flat argument in Cubical Agda;
- a `let` value inside a flat argument that binds no variable before it, as in
  `con (let z = y in z)`. agx cannot tell it from a `let` just outside.

49 small programs, 26 of which Agda 2.8.0 rejects, have the same verdict with
Agda and agx.

[Measurements](../bench/history/2026_12_25_flat_arguments/README.md).
