# Substitute parameters into small record fields

[Decision 1322](1322_small_records.md) admitted only records without
parameters. The builtin `Σ` and the standard library's `_×_` are the
usual pairs, and both have parameters: `Σ A B` has the fields
`fst : A` and `snd : B fst`.

## Admission

A small record type is now a closed application of a record with one
constructor and no indices to all its parameters. Evaluate each field
type of the constructor under the parameter values:

- A parameter variable takes its argument from the type.
- An applied lambda reduces, so `B fst` with `B = λ _ → Nat` is `Nat`.
- A type definition without a split unfolds, so `A × B` becomes
  `Σ A (λ _ → B)`. A fuel of 64 bounds the evaluation.
- A field variable has no value. A field type that depends on an
  earlier field, such as `Σ Nat T` with `T` defined by a split, does not
  evaluate and the record is refused.

Each field type must then be `Nat`, `Bool` or another small record type.
The eight-word and eight-level limits still apply. A lambda passed as an
argument is rebuilt only when its result is closed, so non-dependent
types reify and dependent ones fail.

## Representation

Nothing else changes. A constructor application already omits its
parameters, and a split binds the same fields. The tuple of words needs
only the field count, which the record's single constructor supplies,
because a value exists only where its type was admitted. Projection
functions of parameterized records take the parameters first. A function
whose body projects its last argument reads only that argument and
charges a visit for each parameter.

## Evidence

[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) cover `Σ`, a local
`_×_`, a nested product with a Boolean field returned from a tail loop
and the refusal of a dependent pair, in both evaluators. A
[command test](../../agda-oxide/bin/agx_test.ml) compares `ag2o run`, a
linked executable and a C host. The standard library's
`Data.Product.Base` at `2a5a0dec` (v2.4) also runs through
`ag2o run --include` and `ag2o build --include`. The
[measurements](../bench/history/2026_12_14_parameterized_records/README.md)
show a `Σ` program compiling to the same object as an unparameterized
record.
