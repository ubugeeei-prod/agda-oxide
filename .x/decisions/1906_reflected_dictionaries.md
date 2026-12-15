# 1906. Follow a projected reflected dictionary to its worker

Agda Prelude derives QuotableList as a one-field dictionary with a
separate worker. Recursion through the field passes a shorter list.
Comparing only the arguments of the dictionary loses that list.

Retain the origin of named instances defined through defineFun. Look
for a single constructor with one field in an unguarded group. Require a
non-coinductive record, a worker in the same recursive component and
the exact binder prefix in order after instantiating solved metas.
Only a matching projection at full arity can redirect to that worker.
Keep the existing scan of every argument and the ordinary edges for
unprojected calls. No recursive definition is marked terminating early.

Pinned Agda 2.8.0 and all four evaluator modes accept the reflected
predecessor call and reject the reconstructed successor. The latter now
fails on the worker. The record-literal rejection from
[instance search](0483_instance_search.md) still holds. The upstream
checker accepts an analogous handwritten constructor application where
the literal fails. The two can have identical checked bodies. Recognizing
written constructor origin remains open. No handwritten definition gains
the reflected marker.

The 65 termination, 65 metaprogram and 95 instance cases passed, including
the differential suites. [Process controls](../bench/history/2026_12_15_reflected_dictionaries/README.md)
cover the generated constructor case. The original Quote.agda passed
upstream double checking and advanced through QuotableComparison here.
Inspection of a signature in QuotableLessNat is still blocked.
