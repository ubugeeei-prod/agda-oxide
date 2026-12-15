# Show fixture names in native test progress

The bounded activity line truncated the repeated words in
`owned fixture dumps / match the …` before reaching a filename.
When a case and its completion arrived together, the summary also
replaced the last case with the group name before the next refresh.

Keep the latest case through its own group summary and let a different
group replace it. Show the dump kind or conformance shard beside the
basename at refresh time. The raw logs retain the full path and case
description. Compact mode counts cases without storing activity labels.

Replay of a 985,136-byte native stdout log from `5022dd6e2` in 16 KiB
chunks gave 5,069 groups and 7,538 tests in both modes before and after
the change. A simulated refresh after each chunk showed
`lossless / sized_recursion.agda` where the old line showed only
`owned fixture dumps`. Across 20 passes on the pinned compiler, allocations
went from 52.05 to 51.13 MB in rich mode and 49.77 to 26.32 MB in compact
mode. CPU time varied across the two pairs (43 and 30 ms before, 44 and
42 ms after in rich mode). This measures log processing only.
