# Keep conversion dispatch within its judgment boundaries

Put general conversion in Unify_conversion and place its supporting
judgments with clause heads, rigid spines, interval normal forms, path
applications, scoped solving, and injectivity. The Unify facade keeps
the original entry points and creates one portable record for shared
recursive calls. Ordinary recursion inside conversion stays direct.

The interval inclusion scan visits literals in the same order and
charges each candidate at the same point. The relation-body view
recognizes a fixed pair of applications and returns the head and
captured variable in an unboxed product.

Unify occupies 506 lines. The largest edited implementation has 651
lines. The strict source audit and the 252-case native suite pass. Agda
2.8.0 checked all nine affected specifications. The CLI replays retained
every result with paired instruction means from −0.71% to +0.12%. Five
native allocation controls improved and 155 matched. The full native
suite retired 7.7% more instructions, which remains a measured follow-up.

[Measurements](../bench/history/2026_12_15_unify_conversion/README.md)
