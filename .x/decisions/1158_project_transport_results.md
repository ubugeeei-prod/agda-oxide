# Project a transported function's result after replaying its arguments

In d944ba1f a direct projection of a transported function field
can wait until the caller needs its value. Applying the function
extends its pending spine. A second projection observes the record
the function returned. Saving that projection in the spine as well
made quotation return an unreduced transport where checking the next
endpoint needed the computed field.

[Replay the function and its arguments](../../agda-oxide/semantics/core/eval/eval.ml)
before selecting that field. The initial function projection and
ordinary applications stay suspended. The [regression test](../../agda-oxide/semantics/core/eval/eval_test.ml)
compares both fields of a pair after two arguments with the result
of forcing first. It failed with the previous evaluator. All four modes
now agree and the original non-record result still checks.

## Cubical checks

Compare development builds with the pinned OxCaml compiler on Apple
Silicon, both including the grouped constructor fix. Run each original
file in Cubical f92da774 with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/Cubical/PATH`.
Single runs under concurrent load are controls for regressions.

| Path | Before | After |
| --- | --- | --- |
| Categories/Instances/Sets.agda | Type mismatch at 140:15 | 96 definitions |
| Data/FinSet/Base.agda | Steps exhausted | 19 definitions |
| Foundations/Univalence.agda | 89 definitions | 89 definitions |
| Foundations/Equiv/Properties.agda | 82 definitions | 82 definitions |

The two successful controls had identical stdout. Univalence used
803,090,443 then 802,653,758 instructions, 0.12 then 0.11 user seconds
and 31,244,288 then 31,080,448 bytes of peak RSS. Equiv.Properties
used 2,002,443,695 then 2,002,822,498 instructions, 0.28 user seconds
in both runs and 52,346,880 then 53,329,920 bytes of peak RSS.
The open performance question is how much repeated projection of
one suspended application costs in a large record.
