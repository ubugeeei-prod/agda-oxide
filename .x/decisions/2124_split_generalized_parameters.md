# 2145. Bind generalized parameters in separate datatype definitions

Agda Core's `Rules.Typing` first stopped at the definition of
`TyTerm`. The definition explicitly binds a hidden scope parameter
that was inferred in the earlier signature. When a datatype or
record defines its body separately, align the written parameters
with the whole telescope. The signature's generalized binders can
be rebound or omitted. In combined declarations they retain their
original names. Labelled patterns remain invalid in record headers.

A variable from a `variable` block that appears independently in
a constructor type cannot be identified with an existing outer
parameter by checking a later argument. Reject such an identification
even when the definition did not name that parameter.

The same root then reached a typed telescope let. Its annotation
refers to the enclosing signature's generalized arguments. Reuse
that generalization while checking the annotation. Re-quantifying
the names left the outer parameters equated to fresh local variables.

Agda 2.8.0 with `--no-libraries --double-check` and Ag2O agree on
renamed, named and omitted datatype parameters, positional record
parameters, and shared telescope let indices. Both reject a missing
label, a labelled record pattern, a renamed parameter equated with
an independent variable, a wrong let value and distinct generalized
indices. One independent discrepancy remains. When a typed let
forces an index variable to a concrete constructor, the old and new
checker both accepted a reduced case rejected by Agda.

[Original root and equivalent control](../bench/history/2026_12_16_split_generalized_parameters/README.md)
