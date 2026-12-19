# Expose a shared binder while a projection waits

Release A (431d30f45) and B (the [change](../../../decisions/2649_waiting_binder_index.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7950 and 0.8000 seconds
of user CPU. Maximum resident sizes were 200785920 and 200736768
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.0750
and 1.0100 seconds with peak resident sizes of 133545984 and 133971968 bytes.
