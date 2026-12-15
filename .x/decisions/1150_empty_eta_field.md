# Invert record arguments containing an empty eta record

At line 76 of `Cubical.HITs.James.Stable` two maps in a module
application have to be inferred from their values on lifted units.
The reduced equation `?g (lift tt) = true` illustrates the obstacle.
The outer constructor already admits inversion by record eta. Its
inner field is itself a constructor, so looking for a variable there
used to leave the equation blocked.

When inspecting the fields of an eta record, accept a constructor
with no supplied fields only if its declared field count is zero.
Require its owner to be a defined record with eta, no projections
and precisely that constructor. In particular, a partially applied
constructor can have an empty argument list despite having fields.
The empty record contributes no variables. Advance the field index
without adding an inverse entry, retaining the projection numbers
of the other fields.

The safe [EmptyField example](../../agda-oxide/semantics/core/rename/rename.agda)
proves that rebuilding a payload from its other projection restores
the whole record. Agreement on the reduced inputs implies pointwise
agreement on arbitrary payloads. It also checks that inference picks
the surviving projection. These are specification and source checks.

The [controls](../../agda-oxide/semantics/elab/constraints/metas_test.ml) leave
the map unresolved for a no-eta record, ordinary constructors, a
nonempty record and its unapplied constructor. This rule does not
attempt recursive singleton search. See the [library check and
measurements](../bench/history/2026_12_14_empty_eta_field/README.md).
