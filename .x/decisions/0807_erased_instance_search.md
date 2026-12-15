# Check the quantity of an instance at its use

The restriction in [0792](0792_erased_instance_helpers.md) prevented a
run-time use but also rejected valid local evidence in Haskell.Extra.Erase.
Check the declared quantity when committing a candidate. Dropping erased
names from the candidate set would silently choose a different instance
when two candidates match. Agda 2.8.0 reports ambiguity in that case.

Keep the quantity on a named declaration, including a scoped instance or
a postulate. Before a chosen name can unfold, inspect its head and each
projection along the path to it. Keep section arguments subject to their
own modalities. Names introduced by a record pattern also need to carry
the quantity of the projection. Without this step a lambda destructuring
an erased field could read the field directly at run time.

Both checkers accept erased evidence for a compile-time argument
and reject a run-time read for local definitions, top-level definitions
and both ways of nesting postulate and instance blocks. They agree on
the rejection of an erased projection and a pattern-bound field. Agda
can leave a projection constraint unsolved where agx reports the erased
candidate directly. For a direct read of a pattern-bound field, Agda
names an erased variable and agx names the local definition.

Haskell.Extra.Erase and Haskell.Control.Monad now check 18 and 1
definitions. The [tests](../../agda-oxide/semantics/elab/constraints/instances_test.ml)
exercise the boundary through source terms.
[Run-time control](../bench/README.md#erased-instance-search).
