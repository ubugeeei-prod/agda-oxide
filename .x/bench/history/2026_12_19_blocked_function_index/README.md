# Recover the index of a function-valued clause

Release A (b0009dbbe) and B (the [change](../../../decisions/2562_blocked_function_index.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8000 and 0.9625 seconds
of user CPU. Maximum resident sizes were 200097792 and 200736768
bytes respectively. Other checks ran concurrently.

The [repeat after the tests](repeat.tsv) returned the same output.
Mean user CPU was 0.7750 and 0.7700 seconds, with peak resident sizes
of 200048640 and 199999488 bytes. The first two B processes in the
concurrent run overlapped the release test build.
