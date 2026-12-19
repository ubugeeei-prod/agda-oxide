# 2795. Constrain a final lambda from the function target after an instance

In Order.Morphism the call to `set-injective→is-embedding!` inserts a
set witness before an injectivity proof. Its lambda uses the hidden
endpoints of the proof to select a dual and then a function action.
As long as their types are open the endpoints can contribute unknown
instance fields. The ordinary application planner can already delay
the lambda until the function result determines those types.

Continue planning past an inserted instance in Cubical code for a
final written lambda and an explicit function target. Preserve the
earlier paths for clauses and record laws. Keep the instance obligation
and check the lambda against the resulting domain.

The reduced example calls a hidden endpoint with a named Boolean
argument. The previous build attempted that call on an unknown type.
Agda 2.8.0 and the changed build accept it and reject both an argument
of the wrong type and a missing instance. [Checks and control](../bench/history/2026_12_19_cubical_mini_order_morphisms/README.md).
