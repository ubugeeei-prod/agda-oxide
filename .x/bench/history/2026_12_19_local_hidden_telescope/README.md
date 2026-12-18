# Wait for the hidden telescope of a local function

Release A (a2fc0db01) and B (the [change](../../../decisions/2564_local_hidden_telescope.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8175 and 0.8225 seconds
of user CPU. Maximum resident sizes were 199819264 and 199770112
bytes respectively. Other checks ran concurrently.
