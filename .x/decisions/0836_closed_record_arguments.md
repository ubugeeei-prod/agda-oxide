# Share closed record arguments in copied signatures

At `0f4954c2`, checking just the imports of `Data.Rational.Solver`
succeeded, but applying the solver module exhausted the default budget.
A two-second sample of the failing process found 248 of 427 main-thread
samples in the quotation of member signatures in `Applied_modules.apply`.
Quoting a record under a binder can evaluate every field, including
functions whose bodies the signature never needs.

After checking the arguments normally, keep their syntax when the
context has no slots, no local types are deferred, and an argument is
a record constructor with fields. For a member with a syntactically
visible telescope, drop exactly its consumed binders and substitute
their arguments in the remaining type, including tactics. A closed term
needs no shift under a binder. Bound the traversal by the ordinary
kernel step and depth limits. Preserve the original quotation path for
open arguments and telescopes exposed only by reduction.

Agda 2.8.0 with `--double-check` accepts the full module and a reduced
example. Both checkers accept the computation of a copied member and
reject changing the first argument, the record or the remaining index.
The test also checks resource exhaustion one step below the measured
cost. The [paired runs](../bench/history/2026_12_12_closed_record_arguments/README.md)
cover accepted workloads and record the small control slowdown.

It remains open whether extending this to open arguments would repay
the cost and complexity of lifting across the remaining telescope.
