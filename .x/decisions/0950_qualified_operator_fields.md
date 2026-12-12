# Resolve qualified field operators in copatterns

At [81e9a119](../bench/history/2026_12_13_package_coverage_81e9a119/README.md#qualified-operator-fields)
a qualified operator at the head of a clause always produced a definition
error. In `Op.- snd (sample n) = λ _ → n` the clause defines `sample`.
Only the outer projection belongs to the module Op.

Resolve the complete operator name, including its holes, in the module
of the initial part. Reuse the lookup for syntax declarations. A local
variable can shadow an unqualified operator. A missing or non-field
entry under the qualifier cannot fall back to a local field. When a
projection has a record operand, recursively recover its head and pass
the other operands on as patterns. The existing copattern planner checks
the record identity, coverage and field type. Keep rejecting a qualified
function definition.

Agda 2.8.0 with safe double checking and all four agx modes agree on
a prefix field, a nested projection and an infix field with an extra
operand. Both reject a wrong result type, the wrong record with a
same-spelled open field and qualified ordinary operators with or without
a local field. The patterns, copatterns and operators suites passed 83
named cases including their differential groups.

The first 216 lines of Cubical.Algebra.AbGroup.Base at f92da774, with
only its module name adjusted, pass Agda under its library flags and all
four agx modes (169 definitions). Through line 220 the checker reaches
the step limit while computing a transported record projection. This
change alone does not establish a new package success. See the
[paired comparison](../bench/history/2026_12_13_qualified_fields/README.md).
