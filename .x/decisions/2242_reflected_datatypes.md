# Declare and define datatypes through reflection

`unquoteDecl data D constructor c₁ … cₙ = m` was refused as unsupported.
[`2240`](2240_self_hosting_recount_and_default_modalities.md) listed it
as a remaining gap between Agda 2.8.0 and ag2o. `standard_library_meta`
(`Tactic.Derive.HsType`) and the upstream tests `Succeed/UnquoteDeclData`
and `Issue7576b` use it.

## Semantics

`unquoteDecl data` reserves the datatype and constructor names like
`unquoteDecl`, and records which reserved name is the datatype.
`Reflection_datatypes` implements the two operations Agda's metaprogram
uses:

* `declareData D n A` checks `A` as a type in the declaration's context.
  It binds the first `n` arguments as parameters and fails with Agda's
  `Cannot shave n parameters off type A` when `A` has fewer. The rest must
  be indices that end in a sort which does not depend on them. Without K,
  each index must fit in that sort, as for a written header.
* `defineData D cs` checks each constructor type under the parameters, as
  Agda does. Its target must be `D` applied to the declared parameters,
  and its sort must fit in the datatype's sort. Constructors with
  `quantity-0` are erased. Linear index fields, positivity, the datatype
  module and constructor scope entries are computed as for a written
  datatype. A reflected `abs ""` field is named `_`, as a written arrow
  names it.

Pattern matching, coverage, termination and evaluation then treat the
datatype like a written one.

## Conservative refusals

* A datatype that the declaration declares but never defines is refused.
  Agda uses it like a postulate (`Issue7576b`), which would accept an
  unchecked declaration.
* `unquoteDecl data` under module parameters is refused. The reflected
  references would need the module parameters applied.
* `defineData` may only define constructors named in its
  `unquoteDecl data` declaration, not names from `freshName`. Agda 2.8.0
  panics on the latter (`Unbound name`).

## Verification

* Agda's `Succeed/UnquoteDeclData` is accepted. `Fail/UnquoteDataErased`,
  `Fail/UnquoteMissingDeclaration` and `Fail/Issue7576` are rejected with
  Agda's messages. `Fail/UnquoteDataClash` is refused under module
  parameters.
* The new tests in `reflection_datatypes_test.ml` cover the following:
  - computation and coverage on a reflected natural-number type, and
    termination of functions over it;
  - an indexed vector family;
  - negative occurrences, a constructor too large for its universe, and
    wrong targets or parameters;
  - each conservative refusal above.
* Feature case `ch49_reflection/ex13_generated_datatype` is accepted. The
  feature matrix rises from 1,009 to 1,010 matching cases of 1,076.
* `reflection_datatypes.agda` models parameter shaving and the
  reserved → declared → defined protocol. Pinned Agda and all four ag2o
  modes check it.
