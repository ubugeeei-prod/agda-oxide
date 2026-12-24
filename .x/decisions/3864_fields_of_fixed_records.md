# Pass the free fields of a record that a match has partly fixed

Matching can fix some fields of an eta record in scope. In
`Graded/Erasure/LogicalRelation/Fundamental/Identity` of graded-type-theory, the
proof that a context is empty fixes the length and the context of the record
`as`, and leaves its other eight fields free.

A new metavariable took the rebuilt record as one argument. The equation
`?m … (constructor (as .kᵈ) 0 (as .ts) ε …) … = x` is then not a pattern, so even
a plain variable on the right stayed unsolved and the module stopped at 112:18.
Agda replaces the record by its fields in the context, and its metavariable takes
the ones that are still variables.

`apply_free_fields` in
[`context_pairs.ml`](../../agda-oxide/semantics/elab/scope/context_pairs.ml) does
the same for records of three or more fields. A field counts as

- free when it still is that projection of the record;
- fixed when it is built from constructors, literals and variables that are
  arguments themselves.

The record stays whole when nothing is fixed, or when any field is neither. The
rule needs an eta record without irrelevant fields, and it applies only to typed
metavariables, like the other splits. Pairs keep their own rules. Leaving out a
fixed field loses nothing: the metavariable is only used where the match holds.
The specification proves this for a record whose middle fields are fixed.

`Fundamental/Identity`, `Fundamental/Unit` and `Fundamental/Quotient` now pass.

[Measurements](../bench/history/2026_12_25_fields_of_fixed_records/README.md).
