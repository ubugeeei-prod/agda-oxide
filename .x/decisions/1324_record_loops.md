# Carry small records through recursive helpers

[Decision 1322](1322_small_records.md) kept a small record as a tuple of
words during lowering, which suffices for inlined helpers. A recursive
helper runs as a loop, so its records must live in loop state and leave
the loop as words.

## Arguments

A tail loop carries each record argument as its flattened words, in
field order and depth first, in consecutive state slots. At the start
of each iteration the lowering rebuilds the record's tuple from those
slots, so the body sees the same tuple as an inlined helper. A tail call
flattens each record argument the same way before the backedge. The
words count toward the existing limit of 63 loop words. Typing keeps
every iteration's argument the same shape as the initial one.

A primitive recursion may keep a record parameter fixed. The fixed
tuple is read from the caller's operands, as for a natural, and adds no
state. A record parameter that changes between iterations is refused
there, because the stride analysis covers only naturals.

The recursion position is always a natural. A record word never
qualifies as the decreasing argument of a tail call.

## Results

A loop returns one word to its continuation. A record result needs
every word. The lowering will reserve one register per word when it
meets the call, as it already reserves the call's result slot. When the
base case returns a tuple, the arms of the loop body merge word by word,
with the repeat marker standing in for the first word on the repeating
arm. After a successful exit, the continuation copies the final words
into the reserved registers. Both evaluators keep the registers of the
last iteration, so the copies read the answer of the selected base case.
A primitive recursion would hold a record answer in as many state slots.

The first slice admitted record arguments. The second implements the
scheme above for tail loops: a call reserves the registers, the body
merges its arms word by word and the continuation copies the words.
A record result of a primitive recursion stays refused, because its
answer and seeds use a single state word.

## Evidence

[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) cover a pair
accumulator matched in the clause, a nested record with a Boolean word
rebuilt on every iteration and a fixed record parameter in a primitive
recursion, in both evaluators. Tail loops return records from two base
cases and a nested record with a Boolean word. A primitive recursion
returning a record is still refused. A [command test](../../agda-oxide/bin/agx_test.ml)
compares `ag2o run`, a linked executable and a C host through the
Fibonacci overflow. The [measurements](../bench/history/2026_12_14_record_loops/README.md)
show a pair accumulator compiling to the same object as two naturals,
and [one loop returning a pair](../bench/history/2026_12_14_record_results/README.md)
retiring 26.15% fewer instructions than two loops returning a word each.
