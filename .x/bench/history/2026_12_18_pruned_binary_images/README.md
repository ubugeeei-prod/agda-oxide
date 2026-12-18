# Scope binary data images beneath rigidly blocked calls

Release A (fab6dcc00) and B (the [change](../../../decisions/2555_pruned_binary_images.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3775 and 1.4300 seconds
of user CPU. Maximum resident sizes were 200343552 and 199229440
bytes respectively. Other checks ran concurrently.

The same procedure on TypeTopology [MGS.SIP](sip.tsv) produced identical
output across all runs. Mean user CPU rose from 14.8025 to 15.6125 seconds
and peak resident size from 2663317504 to 2663596032 bytes. The slowest B
run used 17.60 seconds. Mean instruction counts rose by about 0.03%.
