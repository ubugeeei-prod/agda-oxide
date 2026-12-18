# Respect erasure when checking a type before the proof

Release A (34a0a5300) and B (the [change](../../../decisions/2566_early_erased_types.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8325 and 0.9475 seconds
of user CPU. Maximum resident sizes were 199868416 and 200196096
bytes respectively. Other checks ran concurrently.

A [second series](repeat.tsv) after the other local checks finished
gave 0.7750 and 0.7775 seconds of mean user CPU, both peaking at
199786496 bytes. Output was identical across the eight runs.
