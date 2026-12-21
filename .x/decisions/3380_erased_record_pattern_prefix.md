# Wait for record patterns after erased inputs or other patterns

The parser splits `(@0 x y)` into two binders. In a lambda such as
`λ f (@0 _ _) (box x) → x` or `λ f (box _) (box x) → x`, the expected
result of the outer application can supply the record types. A
non-eta record with a pattern directive needs that information
before we can project fields.

Look for an explicit input followed by erased binders or patterns and
a final pattern. Walk the corresponding expected telescope only while
its binder shapes agree. Wait on a flexible spine or a flexible pattern
domain and charge each step. Replay still checks erasure, constructors
and the body.

Agda 2.8 accepts both examples. The regression also rejects both without
the pattern directive or with a hole in the body. Equality's
`Erased/Level-1` moves from 2390:31 to 2431:97. No path is added yet.

See the [control measurements](../bench/history/2026_12_21_erased_record_pattern_prefix/README.md).
