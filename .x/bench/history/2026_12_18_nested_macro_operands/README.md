# Quoting a nested proof macro

Release A (25665a5ea) and B (the [change](../../../decisions/2465_nested_macro_operands.md))
checked the [same four agda-prelude modules](../2026_12_18_local_functor/README.md)
in reference mode with one job. All eight processes produced identical
compact output. The [alternating runs](controls.tsv) averaged 0.4200 s and
0.4200 s of user CPU respectively. Maximum resident sizes were
56344576 and 56033280 bytes. These samples include host variation.
