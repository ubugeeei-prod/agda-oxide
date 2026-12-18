# Erased local record splits

Releases A (48367b9e9) and B (the [retry change](../../../decisions/2590_erased_record_split.md))
agreed on all 85 recorded Cubical Mini paths. All 56 definition
cases passed. No new path is counted here.

The [alternating controls](controls.tsv) used the pinned Cubical Mini
src root, Foundations/Equiv/Fibrewise.agda, one job, default limits,
compact diagnostics and reference mode. Each checked 34 definitions.
Both averaged 0.7025 seconds of user CPU time with 0.01 second
resolution. Peak resident sizes were 71,614,464 and 71,548,928 bytes
respectively. Other checks ran concurrently.
