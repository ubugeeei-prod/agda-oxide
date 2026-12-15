# Separate verification inputs, oracle execution and feature parsing

Keep each authored source within 666 physical lines. The verifier now
dispatches commands and coordinates native builds and proofs. Its private
`Verification_inputs` module discovers sources and emits rules, while
`Oracle` runs the selected Agda suites. The private `Feature_input` module
parses case headers and sibling dependencies behind the existing
`Feature_case` interface. Tests register in the same executables and order.

At `206ffd917`, the original and split test executables printed identical
progress for all 29 verifier and 23 feature cases. Four fixture rule tests
also passed. The original and split verifiers produced byte-identical
check, feature, dump, JavaScript and both upstream rule sets on the same
tree. Comparing inventories across the split showed only the new modules,
tests and proofs. The longest changed source has 605 lines.

Agda 2.8.0 double-checked the three new safe models of header error counts,
oracle judgments and proof input requirements. These models leave parsing
and process execution to the executable tests. The chapter 39 oracle run
with one worker matched five acceptances and three expected rejections.
