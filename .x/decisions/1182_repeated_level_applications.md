# Compare repeated level applications after their arguments settle

[Retrying rigid levels](1172_rigid_levels.md) preserves a maximum while
other constraints solve its arguments. The head of each application
stays neutral. For example, after both indices become `l`, the maximum
`β i i ⊔ β i j ⊔ β j j` can still have three entries. Its value is
`β l l`, even inside a larger maximum containing `α l`.

Keep the ordinary conversion check for equal counts. For differing
counts, require equal constants and inclusion **in both directions**.
Each match requires the same shift, rigid head and spine length. Each
elimination must apply the same bare variable or the same closed level
after forcing. An unsolved argument, a projection, operand capture or
active rewriting prevents this comparison from succeeding. No equation
assigns a metavariable here. The usual retry and failure paths remain.

Only try the extra search with at most eight atoms on the shorter side.
That bounds candidate pairs by eight times the larger length per direction.
Each same-offset candidate and each operand comparison consumes a step.
Larger pairs of maxima remain an open completeness question.

[The mutual inclusion proof](0579_level_equality_and_differential.md)
applies to the specification even with repeated atoms. Its numbered
variables abstract away the implementation's forcing and conversion.
The kernel tests exercise postponement, retry, shifts and exhaustion.
Source tests cover mixed maxima, missing and surplus atoms, and an
unresolved implicit. See the [control measurements](../bench/history/2026_12_14_repeated_level_applications/README.md).
