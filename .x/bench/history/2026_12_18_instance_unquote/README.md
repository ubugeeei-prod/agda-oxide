# Checking generated definitions in instance blocks

Release A (ca76aa33a) and B (the [change](../../../decisions/2489_instance_unquote.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.4575 s and
0.4575 s of user CPU respectively. Maximum resident sizes were
54870016 and 54820864 bytes. These samples include host variation.
