# Retain a case motive until the scrutinee has clauses

A call to a forward declaration may become a constructor or stay
neutral. Committing to either before its clauses arrive can change
the disambiguation of an overloaded constructor in the case motive.

Look for an unguarded equation between a datatype and a metavariable
whose last argument is blocked on another pending function. Require
an overloaded constructor whose expected type is headed by that same
metavariable. A nested definition can leave the choices to its owner.
At the top level, save the body and signature ranges for the existing
group closure check before termination. Do not assume the pending
function is injective or that it must keep its arguments.

The [control](../bench/history/2026_12_19_pending_case_motive/README.md)
uses the same workload as the application-order change. Agda 2.8.0
and the release checker accept a forward declaration that splits on
the supplied list. Both still reject a constant implementation. A local
variable and an applied postulate still select the expected constructor.
