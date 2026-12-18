# Infer levels before generalizing mixed record parameters

Release A (ec06ae4ec) and B (the [change](../../../decisions/2567_mixed_record_parameters.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7950 and 0.7975 seconds
of user CPU. Maximum resident sizes were 199802880 and 199819264
bytes respectively. Other checks ran concurrently.
