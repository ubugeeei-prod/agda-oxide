# 1647. Separate mixed heads and copattern boundaries

Keep field planning and declaration visibility in `copatterns.ml`.
`copatterns_mixed_heads` groups ordinary and projected clauses, while
`copatterns_path_fields` owns field parts, endpoint checking and
refutation. Re-export the field interface through `Copatterns` and
reuse the matching registered test modules. No callback or state was
added. The longest of the three implementations has 548 lines.

Separate the existing partition facts, mixed-head examples and stream
endpoint examples into matched safe proofs. The original proof root
re-exports them and retains the field visibility and eta laws. Agda
2.8.0 checked the three modules ignoring interfaces. Agda Oxide checked
all three roots in all four modes. These examples and models specify
selected obligations.

The 155 cases for copatterns, patterns, clauses and with-clause relevance
passed. Comparing 25 additional inputs in four modes preserved success
counts, step totals and diagnostics. [Replaying the original proof](../bench/history/2026_12_15_pattern_modules/README.md)
kept reference allocation and the one-step-short resource failure.
Remove only the migration allowance for `copatterns.ml`.
