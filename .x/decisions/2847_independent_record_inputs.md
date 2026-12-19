# Restrict an independent record input of a shared metavariable

In Functor's proof about natural isomorphisms, the object at
which a transformation is evaluated must be independent of the
transformation. The pending equation compares the same unknown
at a fresh input and at a record built outside that binder.

Keep the original variable intersection rule. For a saturated
eta record and a fresh variable in the last slot, require identical
prefixes of distinct variables and check that the binder occurs
in neither the prefix nor the record. Narrow only this slot.
The original equations must still pass on retry.

The adjacent Agda proof establishes the constant function property
for a fixed replacement. The executable tests cover both orders,
a dependent field, a changed prefix, disabled eta, retained and
frozen metavariables, and use of the remaining input. The release
checker advances from line 556 to 695 of Functor. No credit is
recorded. The first control took slightly more CPU and the second
mean was unchanged.

See the [control measurements](../bench/history/2026_12_20_independent_record_inputs/README.md).
