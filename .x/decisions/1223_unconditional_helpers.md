# Reach a recursive helper through ordinary functions

A single bounded loop can serve callers such as `powerOfTwo = pow 2`
in `main n = n + powerOfTwo n`. Requiring the immediate caller to be
the entry made that refactoring fail. Keep the one-loop representation
from [decision 1215](1215_loop_result.md) and track the instruction
stream where a call occurs.

Only the single entry body starts with an available call site.
An ordinary function inherits the site when inlined. Each branch
saves the enclosing site, disables suspension while building its block
and restores the site on return. This prevents a recursive call in a
conditional arm from being executed for every input. Suspending stores
the setup, operands and answer slot together. A later call in the same
stream fails even when the two calls belong to different functions.
Errors discard the entire plan. Existing definition order checks,
visit accounting, fuel and overflow handling remain in force.

The nested positive case failed before this change. Both evaluators
now accept two intervening calls, a partial application and a resumed
expression using precomputed values. Negative cases include a call
through a wrapper under a split and two applications of a wrapper.
The CLI suite checks the executable and a separately linked object,
including error returns. The existing exit model covers the same loop
plan. Correctness of the inlining pass remains an open proof obligation.

A mutation that enabled suspension inside a branch survived tests with
just one conditional application. Returning from the branch discarded
the captured site, so the missing unconditional call still caused a
rejection. A new test puts a call outside the split as well, in both
operand orders. It caught the mutation admitting `outer x + count x`
when the zero arm of `outer` also called `count 4097`. The unmodified
reader rejects both orders and accepts both nonrecursive controls.

[Measurements](../bench/history/2026_12_14_loop_wrappers/README.md)
compare the same calculation with and without a wrapper.
