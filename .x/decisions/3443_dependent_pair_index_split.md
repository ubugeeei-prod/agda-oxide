# Expose dependent fields before refining a pair index

A relation indexed by the first field of a dependent pair can refine that
field while the second field is still represented by a projection of the
original argument. If a later row matches the second field, splitting that
projection fails. This occurs in the local extensionality proof at line
454 of TypeTopology's `Ordinals.Exponentiation.Grayson`.

When the penultimate index is a direct first projection and an active
constructor pattern decomposes its receiver, split the receiver first.
Reuse the equality split's requirement for a flexible, relevant, unsealed
two-field eta record. The normal clause compiler checks its fields, the
relation indices, coverage and the right-hand sides. The receiver becomes
a constructor, so this cannot repeatedly select the same pair.

Agda 2.8.0 accepts the packed-vector example and reduces the result to its
head. It rejects the deliberately unequal result. The previous checker
stopped at the vector pattern for both. Grayson reaches the checking step
limit after this fix and remains outside the verified file count.

See the [control measurements](../bench/history/2026_12_21_dependent_pair_index_split/README.md).
