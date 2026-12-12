# Preserve field types when inverting sized constructors

Data.W.Sized needs both indexed constructor injectivity and widening
through the second parameter of a dependent pair. Data.Container.Fixpoints.Sized
imports this module. Both pass Agda 2.8.0 and all four agx evaluators.

* Follow the size successor step of Agda's `Rules/LHS/Unify.hs` for a
  linear variable under builtin successors at an index root. Reject
  repeated fields, fixed infinity and arbitrary functions as certificates.
  Keep equalities on all unforced fields, including equal payloads.
* Use the existing positivity result for a strictly positive type parameter
  independent of the remaining telescope when checking size polarity in a
  constructor field. Retain the cached comparison rules for the datatype.
* Solve new size constraints before matching a top-level signature with
  no pending equations or inherited constraints. Limit fallback to fresh
  endpoints and keep frozen variables, prior obligations and local
  signatures out of defaulting. See [0812](0812_size_signatures.md).
* Carry each field's equation type through a certified indexed split in
  sized mode. Skip a certified field only when its two values convert.

Agda traces with `-v tc.size:25 -v tc.lhs.unify:20` explain the last two
rules. For a size bound directly in a signature, the two constructor
sizes can solve to that variable. With a generalized size Agda defaults
the inferred endpoints to infinity. A trial treating frozen metas as
ordinary rigid levels incorrectly accepted equality between two fields
of the smaller type. A variable can be solved only at the equation's
exact type. The positive control infers the second field at infinity,
as in `sup-injective₁`. The negative control explicitly gives both
fields the smaller type. The tests preserve that distinction as well
as negative size occurrences and the rejection of reverse widening.

These are executable checks outside Agda's safe fragment. General
higher-dimensional index unification remains open.
[Paired measurements](../bench/history/2026_12_13_sized_constructor_fields/README.md)
