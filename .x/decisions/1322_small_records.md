# Lower small records to tuples of words

After naturals and [Booleans](1317_boolean_words.md), the next data
shape for the [unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml) is a
small record, such as a quotient and remainder or the pair of
accumulators of a Fibonacci step.

## Admitted records

A small record is a checked record type with one constructor, no
parameters and no indices, defined before its use. Each field is
relevant and of type `Nat`, `Bool` or another small record, so nesting
is finite. After flattening, a record has at most eight words. Records
defined by copatterns, records with parameters such as `Σ`, and
recursive or irrelevant fields are refused.

## Representation

A record value has no runtime layout of its own. During lowering it is
a tuple of operands, one per flattened field, each a word for a natural
or a Boolean. The lowering inlines every non-recursive helper, so a
record never has to cross a call boundary at runtime.

- A constructor application reads its fields left to right and builds
  the tuple. It emits no instruction.
- A projection, either `Proj` or the projection function the checker
  generates, selects one component of the tuple.
- A split on a record argument binds its fields in order, exactly as a
  successor split binds its predecessor. It emits no test.
- A natural or Boolean split whose arms return records merges each word
  separately. The first word's split carries both arms' instructions.
  Each further word is a split with empty arms that reads the registers
  the selected arm already wrote. Only the selected arm's failure
  reaches the result, as before.

Each record handle reserves one unused register slot so that the tuple
can be found from its operand. No instruction reads that slot.

## Entries, helpers and limits

The entry stays `Nat → Nat` or `Nat → Bool`, so the command output and
the object ABI are unchanged. Non-recursive helpers may take and return
small records. Recursive helpers with record arguments or results are
refused in this slice. A later slice can carry their words as
consecutive loop state, within the existing limit of 63 loop words, and
give a record result the same encoding as several answers. The
256-visit admission budget counts every constructor, projection and
field binding.

## Evidence

[RecordWords](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) shows that selecting each
word of two equally long tuples on one test gives the selected tuple,
and that projecting the merged tuple equals selecting the projections.
Swapping the arms of the word selection broke the proof. Agda 2.8.0
with safe double checking and all four Ag2O evaluators checked 701
definitions. [Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) cover
constructors, projections, record splits, a closed record, a nested
record with a Boolean field, records returned from both arms of natural
and Boolean splits and a fold calling a record helper, in both
evaluators. They also check that recursive record helpers are refused.
A [command test](../../agda-oxide/bin/agx_test.ml) compares `ag2o run`,
a linked executable and a C host. The
[measurements](../bench/history/2026_12_14_small_records/README.md) show
an object identical to the same computation without records.
