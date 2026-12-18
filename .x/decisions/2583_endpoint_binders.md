# Wait for the endpoint type of a pair of binders

In Cubical Mini's Foundations.HLevel.Closure, the proof at line 118
starts with two elements of a family at i1. The family is determined
by the result path. Until then both binders can expose local instance
fields and the action in the proof has no known argument modality.

In cubical mode, postpone a two-binder lambda with an application body
when the first explicit domain is an open family applied to an interval
endpoint. Require two unannotated ordinary binders. Reuse the saved
scope and the existing check of the postponed body. Waiting on arbitrary
family applications broke Foundations.Base at line 200 in a trial.

Agda 2.8.0 and the release checker accept the reduced action and reject
a natural number at its Boolean input. The 151 expression and 126
instance cases passed. The original file reaches a separate section
at 174:46. The [replay](../bench/history/2026_12_19_endpoint_binders/README.md)
adds no path to the inventory.
