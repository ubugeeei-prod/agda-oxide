# Pass anonymous records to local helpers across a single rewrite

Release A (2c0443b4a) and B (the [change](../../../decisions/2540_rewrite_record_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9350 and 0.9200 seconds
of user CPU. Maximum resident sizes were 200327168 and 199688192
bytes respectively. Other checks ran concurrently.
