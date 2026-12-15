# Check projected argument use under function binders

In Cubical.Data.FinSet.Quotients the inferred index is a function type.
Use the [existing nested field check](1105_nested_sibling_fields.md)
for this head too. Inspect the domain and the codomain with its shifted
indices before dropping an unused projection. Keep the original scope,
owner, relevance and eta checks and recheck the equation.

The example FunctionIndex.infer-β in [unify.agda](../../agda-oxide/semantics/core/unify/unify.agda)
proves the inferred result by reflexivity. All four evaluators checked
1,027 definitions. Agda 2.8.0 accepted the specification with safe
double checking. This proves the example only. Three positive and five
negative controls also agreed across the four modes and Agda.
[The module checks and measurements](../bench/history/2026_12_13_colimits/README.md)
include a control with an explicit index.
