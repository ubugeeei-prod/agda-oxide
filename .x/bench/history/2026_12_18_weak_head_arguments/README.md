# Keeping checked arguments during datatype reduction

Release A (ee0a92e87) and B (the [change](../../../decisions/2479_weak_head_arguments.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.2675 s and
0.2650 s of user CPU respectively. Maximum resident sizes were
54493184 and 54476800 bytes. These samples include host variation.
