# Align omitted positional implicits across projections

In a mixed definition, one projection may spell out positional
implicit variables while its siblings omit them. Recognize a single
variable inside braces at the start of the telescope. Preserve
the pattern itself for checking and require the existing freshness
test against all clauses that omit it. Constructor patterns and
conflicting spellings still block the merge.

The reduced pair example checked with Agda 2.8.0 and double
checking. The native suite checks which of two implicits is
returned and rejects the opposite equality. Focused tests passed.
The finite sequence quotient proof previously stopped with a
missing nested field at line 168. Can the subsequent equivalence
proof be checked within the default budget?

See the [control measurements](../bench/history/2026_12_21_positional_field_implicits/README.md).
