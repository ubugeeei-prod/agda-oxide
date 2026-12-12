# Preserve a forward signature's scope until its mutual block closes

At `0f4954c2`, four standard library roots failed at
`Data.List.Fresh.Relation.Unary.All:47:22`. Writing `All {R = R}`
locally let the original checker accept the module. In the unmodified
file, the clauses of `append-#` determine the relation of the first list
in `append`. Two separate problems prevented inference.

* Generalizing the second signature widened open metavariables from
  the first signature with a second copy of the generalized arguments
  and an unrelated element. Only rescope holes born in the current
  signature. A replacement produced by pruning retains the original
  birth mark.
* After checking the first function, its signature was required to
  be complete even though another function of the same mutual block
  still lacked its clauses. Transfer open signature ranges to a pending
  function of that block. Check the body at the usual boundary. The last
  function must discharge the transferred ranges. Leave local definition
  deferral to its existing enclosing check.

Agda 2.8.0 and agx both accept the reduced generalized identity and the
two- and three-function forward references. Both reject incompatible
uses, an unsolved body, an unused open signature and a use after the
block closes. The last control prevents inference from leaking to the
rest of the module.

Both checkers accept the unmodified `All`, `All.Properties`,
`Any.Properties` and `Data.List.Fresh.Membership.Setoid.Properties`
modules from standard library v2.4. All four agx evaluator modes agree.
These are source conformance checks. The
[control measurements](../bench/history/2026_12_12_mutual_signature_scope/README.md)
use explicit relation arguments for equal work across builds.
