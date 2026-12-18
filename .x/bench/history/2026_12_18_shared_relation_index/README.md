# Inferring a shared index before a relation tactic

Release A (934eb00e8) and B (the [change](../../../decisions/2476_shared_relation_index.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.4275 s and
0.4300 s of user CPU respectively. Maximum resident sizes were
55050240 and 54935552 bytes. These samples include host variation.
