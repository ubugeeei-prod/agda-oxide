# Keep the name of a call whose image takes too long to write out

`UF/Classifiers-Old` of TypeTopology ran out of steps, and `UF/index`, which imports it,
stopped at the same place.

## Solutions by name

The file solves metavariables with calls such as `ϕ ● ψ`. The equation is solved with the
value of the call, so the solution was the pair that the call evaluates to, written out as
a term with more than 100 million nodes. Each of the five solutions cost 13 million steps,
and every later use read them again.

[`assign_or_name`](../../agda-oxide/semantics/core/unify/unify_metavariables.ml) stops the
ordinary assignment after 2^20 steps. If one side of the equation is a call of a completed
definition, or a local call that leads to one, the solution becomes that call with renamed
arguments. The solutions then have 201 and 1,844 nodes. If no name fits the scope of the
metavariable, the ordinary assignment runs without the limit as before. Assignments that
finish within the limit are unchanged.

The [specification](../../agda-oxide/semantics/core/unify/unify_metavariables.agda) proves
in a small model that the renamed call and the renamed image have the same value
(`NamedCalls.same-image`).

A limit is needed because names are not better in general. A name loses the image that the
call shares, and every use computes it again
([3856](3856_whole_context_calls.md)).

## One scan of the settled metavariables

Instance search asks whether every metavariable below the completed boundary is solved or
frozen. It visited all of them at every question, so its cost grew with the number of
modules loaded before. The check of closed values already keeps the prefix that it has
visited. Both now use
[`Metas_closed.settle`](../../agda-oxide/semantics/elab/constraints/metas_closed.ml) and
continue behind that prefix (`Store.continue` in the
[specification](../../agda-oxide/semantics/elab/constraints/metas_closed.agda)).

[Measurements](../bench/history/2026_12_28_named_large_images/README.md).
