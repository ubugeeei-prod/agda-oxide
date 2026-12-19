# 2815. Recognize repeated hidden patterns after base clauses

A signature can precede ordinary base clauses before the first split.
Follow consecutive clauses with the same signed prefix until that split.
Nested branches that repeat the entire prefix, including hidden arguments,
cannot change a projection's fixity when the explicit arguments are
identifiers. Continue to refuse a changed head or an added projection.
A focused warning test checks both changes.

Agda 2.8.0 and the updated checker accept an eight-definition example
with a zero base clause and nested successor splits. An unrelated record
copattern used to cause a refusal there. Lexicographic order still stops
at restricted reduction in a proof macro. See the
[control](../bench/history/2026_12_20_nested_hidden_patterns/README.md).
