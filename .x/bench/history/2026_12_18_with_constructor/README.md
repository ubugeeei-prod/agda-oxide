# Resolving overloaded constructors before with-abstraction

Release A (550f75c55) and B (the [change](../../../decisions/2483_with_constructor.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.4400 s and
0.4400 s of user CPU respectively. Maximum resident sizes were
54771712 and 54755328 bytes. These samples include host variation.
