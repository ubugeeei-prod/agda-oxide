# Let the outer result determine a nested copattern

In Codata.Sized.M.Properties, the constructor `inf` wraps a pair
whose second component proves a relation by copatterns. Lines 51 and
59 use the enclosing result to infer recursive arguments. Checking
the pair before the result left equations against the force projection
of an unknown function. The inner declaration had to solve its holes
before the outer constructor learned its indices.

Use the [application planner](0966_section_operand_domains.md) when
a constructor operand contains a clause lambda in the immediate
application, including a parenthesized pair. The planner compares the
result before checking independent fields. Inspect one application
layer through parentheses to keep nested constructors from rescanning
the entire subtree. Other levels can still need more information.

Agda 2.8.0 accepted the unmodified standard library module in ordinary
mode. Its internal check [stops in an import](../bench/history/2026_12_13_package_coverage_de82bcc9/README.md#sized-container-inference).
All four agx modes checked its 20 definitions and the 199 definitions
in [heads.agda](../../agda-oxide/semantics/elab/expressions/heads.agda). Agda
double-checked that specification, including the computation of
`NestedCopattern.view`. Across six reduced sources both checkers
accepted the inferred, explicit and parenthesized versions. They
rejected a different Boolean argument, an unconstrained hole and
a wrong result. The [tests](../../agda-oxide/semantics/elab/expressions/heads_test.ml)
exercise this through a record without eta.

[Paired measurements](../bench/history/2026_12_13_nested_copattern/README.md)
compare the explicit version on both implementations.
