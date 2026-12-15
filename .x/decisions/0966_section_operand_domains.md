# Infer section domains from the enclosing result

In standard library v2.4, `Relation.Binary.Construct.Union` line 80
eliminates a sum with `[ inj₁ ∘_ , inj₂ ∘_ ]`. The expected type of the
elimination says that each missing operand takes two implicit indices
before its explicit input. Checking either section too early inferred
an explicit input first. Expanding both sections to lambdas worked
because the application planner already delayed those lambdas.

Use the [application planner](0249_check_sections_against_the_application_result.md)
to defer a written section with an unknown domain, including one in
parentheses. Exclude arguments with their own binders or custom checker.
Once the enclosing result constrains the domain, the existing
[section checker](0823_trailing_sections.md) checks the body under the
missing operand's binder. Ordinary partial applications keep their
original meaning.

Agda 2.8.0 double-checked the original module with `--ignore-interfaces`
and the [two injection equations](../../agda-oxide/semantics/elab/expressions/heads.agda).
All four agx modes accepted both files (14 and 185 definitions).
The [native tests](../../agda-oxide/semantics/elab/expressions/heads_test.ml) exercise
direct sections, parenthesized sections and lambdas. Agda and agx both
reject swapped injections and explicit partial applications of `_∘_`.

[Focused package checks and paired timings](../bench/history/2026_12_13_section_operand_domains/README.md)
cover the other standard library occurrences and the cost of planning.
