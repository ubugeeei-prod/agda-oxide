# Preserve the first failure in unary native code

The portable unary evaluator stops at the first failure on the selected
path. The Cranelift emitter evaluates arithmetic and case arms speculatively.
It used to record arena exhaustion after arithmetic had already overflowed,
changing exit status 1 into status 3 for both native JIT and linked AOT runs.
This also affected allocations in a loop after an overflow in its setup.

Record arena exhaustion when its allocation is selected and no earlier
failure exists. Pass failures from a loop's setup into its body when it
can allocate. The existing failure bit still prevents failed iterations
from repeating, and the arena still bounds loads and stores.

The [runtime regression](../../agda-oxide/jit/runtime/nat_erased_test.ml)
checks both orders, an exact-fit arena, and guarded and unguarded loops in
portable and native execution. A checked entry evaluating its successor
before allocating a cell reported status 3 on both native CLI paths at
`2d1cae535`. The same entry now reports status 1 for the largest native
natural and status 3 on input zero with a 16-byte arena. Both cases
produce no stdout.

The [allocating AOT batch](../bench/history/2026_12_15_native_failure_order/README.md)
retired 2.0% more instructions with identical results and median peak
memory. The two code paths leave the ordering of errors unchanged for
programs that never allocate.
