# Resolve operator parts as variables of a pending clause head

In the standard library, `Any-resp-⊆ resp ⊆ pxs` defines
`Any-resp-⊆`. Reading it as a use of `_⊆_` loses the binding for
the proof named ⊆. Cubical's `∂Cube₀₁→∂Cube` at line 94 of
`Cubical.Foundations.Cubes.Base` has a related ambiguity. Its last
pattern ∂ also begins the prefix operator `∂_`, which lacks an operand
here.

Keep the existing readings that define a pending operator. If parsing
fails or only an unrelated ordinary operator fits, try the pattern
grammar once. Accept the prefix reading only if it names a pending
function. Constructor and pattern synonym operators keep their grammar.
Reserve projections even when an operand is missing. The extra field
lookup before reparsing avoids repeating the work for valid copatterns.

Agda 2.8.0 with double checking accepts the reduced with-clause and
prefix cases, including the computation checks, and rejects a wrong
result, repeated variables, incomplete projections and qualified parts
as binders. For `f : ℕ → ℕ` and `f x + y = x`, it reports excess
patterns. The native diagnostic now agrees on the reason for rejection.

On top of [decision 0823](0823_trailing_sections.md), native checks
of the Setoid and Propositional subset properties finish with 456 and
101 definitions. Three further roots reach an unresolved implicit at
`Data.List.Relation.Binary.BagAndSetEquality` line 222. Cubical's
cube file advances to an unresolved implicit at line 151.

[Measured alternatives](../bench/history/2026_12_12_operator_pattern_variables/README.md)
compare the extra cost on projection operators.
