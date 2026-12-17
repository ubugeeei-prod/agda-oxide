# Use an independent path to check a constructor section

In Cubical.Algebra.AbGroup.Instances.FreeAbGroup the map in
`cong (_· (⟦ x ⟧ · ·posFree n x) ⁻¹) (invᵣ ⟦ x ⟧)` has an overloaded
constructor. Replacing the section by its lambda let the path supply
the carrier first. The section lacked both this ordering and the
type evidence available for a named local.

Apply the existing path-first rule to overloaded sections. The path
must still be independent of the function and its family must supply
the domain or meet the existing motive criterion. Keep the macro guard
and application order. In constructor filtering read a section
variable's type from its lexical slot. As for named variables, an
unknown head cannot exclude a candidate. Check the selected constructor
and its written arguments normally.

The [test](../../agda-oxide/semantics/elab/expressions/head_order_test.ml)
uses two carriers sharing the operator and the unit. Both sides of the
section and the explicit lambda succeed. Supplying the wrong unit or
leaving a hole fails. Four evaluators and Agda 2.8.0 agree on nine probes
including the inverse expression with and without lossy unification.
The [proof](../../agda-oxide/semantics/elab/expressions/head_order.agda)
compares the maps on equality by path induction. It does not prove
correctness of constructor filtering.

[Control measurements](../bench/history/2026_12_17_path_sections/README.md)
include both regressions and the resource boundary.
