# Share recently completed reads in projected transport

[The profile](0981_cubical_expansion.md) found repeated values within
one call of the internal recursive quote. A projected field can require
the same closure many times under the same number of binders. Share
only within the level or domain line being constructed. The solution
state and definitions cannot change during this read. Retain the ordinary
path for reference and projection modes, active rewriting and operand
capture. Check depth before lookup. Insert only after successful readback.

Skip leaves and wait for 4,096 compound reads before allocating the
arrays. Use 1,024 buckets with eight rotating slots each. A structural
hash chooses a bucket. Only physical identity and an equal binder level
authorize reuse. Replacement keeps new values eligible even when the
hash sees the same prefix on many closures. No table lives in the state.

[CompletedReadback](../../agda-oxide/semantics/core/eval/eval.agda) models
the key and publication obligations, assuming stable readback. It does
not prove the native traversal. [Unit tests](../../agda-oxide/semantics/core/eval/eval_test.ml)
compare modes, capture, binder shifts, eviction, depth and collisions.
[Results](../bench/history/2026_12_13_cubical_sharing/README.md#projected-readback)
include the still incomplete full input. It remains open how much of
the remaining CPU cost is traversal of syntax after it is produced.
