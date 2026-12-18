# Check record literals after a family index becomes known

In Equality's `Bool` and `Omniscience`, a relation combinator takes a
record literal at a type selected by a hidden index. The checker rejected
the unreduced family as a non-record before another operand could fix it.

Reuse the record obligation for a blocked family with a meta blocker.
Replay in the original scope, checking the fields and unifying the
result with the placeholder. A stuck neutral without a blocker still
takes the ordinary path.

Agda 2.8.0 and the release build accept the indexed example. Both
reject a tag selecting a function and a field of the wrong type.
The pinned modules pass in all four evaluator modes. Control mean
user CPU changed from 0.8075 to 0.8025 seconds.

See the [control measurements](../bench/history/2026_12_19_indexed_record_literals/README.md).
