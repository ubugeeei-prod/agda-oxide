# Quoting a named instance with numeric fields

Release A (14dd58310) and B (the [change](../../../decisions/2478_quoted_instance_name.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.2925 s and
0.2850 s of user CPU respectively. Maximum resident sizes were
54509568 and 54706176 bytes. These samples include host variation.
