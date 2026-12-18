# Solving instance constraints inside reflection trials

Release A (78c4aec4f) and B (the [change](../../../decisions/2481_branch_instances.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.2600 s and
0.2575 s of user CPU respectively. Maximum resident sizes were
54558720 and 54542336 bytes. These samples include host variation.
