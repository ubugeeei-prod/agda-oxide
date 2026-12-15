# Builtin shapes do not depend on the order of the constructors

[Decision 0457](0457_builtin_bindings.md) made `bind_builtin` check the
shape of a datatype bound to `NATURAL`, `BOOL`, `LIST`, or `MAYBE`. The
check orders the two constructors by their numbers of fields, keeping the
declared order on a tie, and gives the first the first role. Agda states
the rule as a shape that the constructors must have. This record proves on
a model that the two agree and that the declared order never changes the
verdict.

The section "Builtin datatype shapes" of
[`pragmas.agda`](../../agda-oxide/semantics/elab/declarations/pragmas.agda) abstracts a
datatype to its own type (`Former`: in `Set`, `{a} (A : Set a) → Set a`,
`(A : Set) → Set`, or other) and the fields of each constructor (`Field`:
the datatype, the element type, or another type). `two` decides a two-role
builtin as `pragmas.ml` does. `Fills` states that the constructors fill the
roles, as declared or swapped. It proves:

- `two-sound`: an accepted datatype fills the roles in the order the check
  reports.
- `two-complete`: when the first role has fewer fields than the second, as
  for `NATURAL`, `LIST`, and `MAYBE`, every datatype that fills the roles in
  either order is accepted, with the roles where the constructors are.
  `natural-complete`, `list-complete`, and `maybe-complete` instantiate it.
- `two-complete-declared`: `BOOL`, whose two roles have the same shape, is
  accepted in the declared order. `TRUE` and `FALSE` then bind by name.
- Evaluated examples: the shapes of `Agda.Builtin` and of
  [`own_natural`](../fixtures/owned/own_natural.agda), which declares the
  successor first, are accepted. The shapes of `large_natural`,
  `list_without_tail`, `single_list`, and `unit_datatype` from
  [`owned/rejected/builtins`](../fixtures/owned/rejected/builtins) are
  rejected.

The model does not represent conversion of types, universe levels beyond
the three formers, `EQUALITY`, `INTEGER`, the primitive types, or bindings
that are not datatypes. It is a specification proof about the model, not a
proof about `pragmas.ml`. The executable evidence remains the cases in
`pragmas_test.ml` and the owned fixtures that 0457 lists.
