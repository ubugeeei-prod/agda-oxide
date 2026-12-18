# Preserving proof heads in nested rewrite clauses

Release A (f1c44863f) and B (the [change](../../../decisions/2475_rewrite_goal.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.3825 s and
0.3650 s of user CPU respectively. Maximum resident sizes were
54886400 and 54722560 bytes. These samples include host variation.
