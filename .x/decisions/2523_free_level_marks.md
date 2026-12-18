# Mark free levels while collecting abstraction dependencies

Sampling MLTT.Completeness.Fundamental showed repeated structural
comparisons during free-level collection. A large telescope made each
occurrence search a list of earlier levels. Each free level already
indexes the parent context, so use one byte per context slot and retain
the same reverse order of first occurrence. Scratch is local to one
traversal. This costs O(context size + visited nodes) work.

The unit test covers repeated occurrences under a binder, encounter
order, a closed lambda and the empty context. Abstraction, auxiliary
and elaboration tests passed. The MLTT.Completeness comparison checks
the same 237 definitions with the same resources and include paths.

See the [control measurements](../bench/history/2026_12_18_free_level_marks/README.md).
