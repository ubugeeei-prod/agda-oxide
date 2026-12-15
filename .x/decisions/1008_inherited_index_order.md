# Order inherited indices and the variables that use them

Two order differences affect positional implicit arguments in
agda-categories. Both can also admit the wrong argument order.

In Category.CartesianClosed.Canonical, the type of `eval-comp` mentions
a generalizable morphism `f`. Its input object becomes a product.
The application of `eval` introduces the right index before the left.
A traversal of the product finds them in the opposite order. Process
the open metas inherited from each solution in increasing identifier
order, as [Agda collects them](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Generalize.hs#L383-L419).
Keep the existing registration order of the declared variables.

In Monad.Graded a hidden index in the codomain of `f` is discovered
after an independent variable `u`. The [earlier ordering](0214_generalization_dependency_order.md)
first emitted ready variables. This moved `u` ahead of `f`, so a
clause binding `f` could no longer bind `u` by name.

## Construct the order from the end

Agda [inserts a dependency before its earliest transitive user](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/Utils/Graph/TopSort.hs#L21-L51).
To reproduce that order for the same acyclic graph and registration
sequence, remove the latest remaining variable with no users and
prepend it to the result. Each variable enters the max heap once.
Retain the single traversal and skip the heap for ordered inputs.
Count duplicate mentions once, charge visits and edges and report a
cycle if any variables remain. The graph and heap use linear space
in the variables and edges. There is no transitive closure to store.

To see why this matches insertion, consider the last registered
variable. Removing maxima leaves a downward-closed set. While a user
of this variable remains, its prerequisites also precede that user.
Deleting the variable but retaining reachability between earlier nodes
therefore leaves their eligible maxima unchanged. Once its last user
is removed, this variable becomes the largest eligible maximum and
is taken immediately. Reversing the result puts it just before its
earliest user, or last if it had none. Induct on the registration count.

A separate enumeration compared the two ordering rules on all 29,281
acyclic directed graphs with five labeled vertices. They agreed.
This checks the algorithms on those graphs. The
[Agda examples](../../agda-oxide/semantics/elab/constraints/generalization.agda)
check the two argument orders and reduction of the witnesses.
Neither establishes native refinement or complete equivalence of
metavariable creation across processors.

[Controls and mutation tests](../bench/history/2026_12_13_inherited_index_order/README.md)
