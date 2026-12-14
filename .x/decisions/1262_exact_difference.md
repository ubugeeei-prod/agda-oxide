# 1262. Use exact differences in selected successor arms

A general Agda natural subtraction must truncate at zero. A predecessor
bound by a successor pattern is different. Reaching that arm establishes
a positive scrutinee, so decrementing it cannot borrow. This also holds
for the remaining steps of a fold, including a two-answer fold. The
initial subtraction of one from a two-answer input remains saturating
since the entry can be zero.

An [advancing argument](1256_advancing.md) has a second exact difference.
For a valid terminal sum `a + n` and a live step `k < n`, the reconstructed
argument `a + n − (k + 1)` is nonnegative. See `Reversed.recover` and
`Reversed.split` in the [model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda).
The existing terminal overflow check still runs before the seed.

Cranelift can emit both arms even when one is dead. A plain I64
subtraction can wrap on an unselected successor. The split discards
its result, overflow flags and repeat state, and a suspended nested
call inherits the path guard. The compiler may use this rule only for
internal operations in those scopes. Never infer it from the spelling
of a user subtraction. The arithmetic model does not prove correctness
of the native branch selection.

The [regression](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) passes a truncated
source difference on a reconstructed argument to a second recursive
function. This checks both kinds of subtraction in one loop. Input 94
spends 4,010 steps. Input 95 would need 4,100. JIT and linked AOT agree
on 0 through 94 and reject the mixed batch 0,95 with status 3 and empty
stdout. Agda 2.8.0 double-checked the source.

Use a private arithmetic variant to distinguish general and exact
subtraction. The portable evaluator keeps one implementation of both.
Introducing a separate instruction increased portable execution time,
and a flag on every binary instruction made invalid combinations
representable. See the [measurements](../bench/history/2026_12_14_exact_difference/README.md).
