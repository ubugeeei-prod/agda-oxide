# Copattern size bounds

Release A (`4c1ebc49d`) and B (the [copattern change](../../../decisions/2577_copattern_size_bounds.md))
checked all 34 pinned standard library files under Codata/Sized with
identical per-file definition counts. Each ran in a fresh process with
one job, compact diagnostics, the library source root and default limits.

The [alternating reference controls](controls.tsv) used
Codata/Sized/Stream/Instances.agda with the same settings. All eight
reported three definitions. Mean user CPU was 0.1125 and 0.1100 s,
respectively. Peak resident size was 44,908,544 and 44,875,776 bytes.
Other checks ran concurrently.
