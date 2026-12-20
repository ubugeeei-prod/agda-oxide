# Reuse polarity for completed field groups

[Two ABBA sequences](controls.tsv) compared OxCaml release builds on
DistLatticeSheaf.Extension before (A, f33b8a51d) and after (B) the
[change](../../../decisions/2883_completed_fields.md). All eight checked 261 definitions. Average user CPU
fell from 10.393 to 8.733 seconds and maximum RSS from 669,253,632 to
598,097,920 bytes. The [earlier control](../2026_12_20_cubical_sheaf_comparison/controls.tsv)
before shared field analysis averaged 8.698 seconds and peaked at
596,918,272 bytes. Other builds and checks ran concurrently.

Each control used reference evaluation, one job, compact diagnostics,
the default budget and `--include .` on upstream Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f. With the same settings
[all four modes](integration.tsv) checked ComparisonLemma's 215
definitions. Reference instructions fell from
[126,817,299,963](../2026_12_20_cubical_sheaf_comparison/integration.tsv)
to 98,802,818,800. Native checks passed 1,389 named cases and `@lint`.
No coverage entries were added.
