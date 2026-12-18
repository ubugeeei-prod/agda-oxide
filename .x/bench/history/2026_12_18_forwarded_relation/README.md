# Recognizing a forwarded record relation

Release A (521253e92) and B (the [change](../../../decisions/2488_forwarded_relation.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.3375 s and
0.3375 s of user CPU respectively. Maximum resident sizes were
55279616 and 54919168 bytes. These samples include host variation.
