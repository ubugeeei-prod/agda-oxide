# Summarize a pure prefix and reuse successful batch positions

The [separation](3880_unary_execution.md) keeps one checked unary plan
for execution and AOT emission. Running every loop step in the portable
evaluator regressed a batch of the nine natural programs by a factor of
20.2 in retired instructions. Keep that path as the explicit
`~native:false` control. The default handles still own zero machine-code
bytes. The specializations use no instruction-set assumptions.

## At loop entry

The erased front end can express a fold with three words of state. Read
the actual remaining count, starting index, seed, captured constants and
fuel after the setup block. Match all successor instructions including
the next-state transfer. Only nonnegative operands, a zero starting
index, disjoint state and ordered temporaries qualify. The accepted
successor overwrites each of its temporaries on every execution. No
capture can refer to one of them.

Use at most `min (left - 1) fuel` steps if `left > 1`. Keep the final
successor and the exit arm live. A later reader can observe a temporary,
and requesting a repeat at zero fuel may still overflow before reporting
exhaustion. Each summarized step costs one original reentry. A miss
leaves the state unchanged.

- The triangular sums involve at most 4,096 terms. A sum of residues
  splits into complete periods and one remainder. A divisor larger
  than every index needs no successor computation.
- For a decreasing progression check the smallest term before computing
  the distance. Add the rectangle at this height and the triangular
  excess. All contributions are nonnegative. Overflow of their sum is
  equivalent to overflow of an included addition. Forming a rectangle
  at the largest height could reject a valid result.
- Repeated products retain each checked multiplication. No other effect
  or branch in a step may be elided.

## Within a batch

Repeated inputs dominated the remaining work on nested folds. In loop
batches of at least 32, index up to 128 previously completed outputs by
the low bits of the input. A full word comparison resolves collisions.
All positions start with the same per-input limits and empty logical
arena. The table cannot survive an error, a new call or an edit. A miss
takes constant work even if every input selects the same slot.

[The model](../../agda-oxide/jit/runtime/nat_jit_fold.agda) proves the
fuel decomposition assuming the prefix state is correct. It does not
verify the pattern matcher or numeric formulas. Differential checks
exercise the latter, overflow priority, collisions and live temporaries.

[Measurements](../bench/history/2026_12_28_unary_execution/README.md)
include losses on distinct inputs. How much of the remaining general
loop dispatch can a target-independent implementation remove?
