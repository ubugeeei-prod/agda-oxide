# 1256. Reverse successor updates on recursive calls

A single-predecessor expression can use a parameter that advances
once per call. For example `sum a (suc k) = a + sum (suc a) k`
has to remember a different a at each depth in a direct evaluation.

In [Nat_jit](../../agda-oxide/semantics/jit/runtime/nat_jit.ml) inspect the first self
application under a separate bound no greater than the remaining
admission budget. A 64-bit mask records the advancing positions of
an at most 63-argument function. During ordinary lowering check every
call against its expected binders, predecessor and mask. Reject
inconsistent updates, permutations and larger increments. The
second-order loop still requires all other parameters to be fixed.

For input n start at the terminal parameter a + n. Compute the
checked sum only on an active path and before evaluating the seed.
Even an ignored terminal argument must fit. During iteration k read
a + n − (k + 1). The index is already present in the loop. Distinct
registers for these reads keep parameters separate even when two
entry arguments coincide. The portable evaluator, native JIT, object
and executable retain the existing loop state width and fuel policy.

The [Reversed model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves exact
subtraction, agreement with the source recurrence, overflow priority
and the cost of successful and exhausted runs for one advancing
parameter without nested work. Agda 2.8 and all four Ag2O modes
checked 364 definitions. All five rejected mutations to the index,
seed, overflow check and iteration count. This models a loop and
does not establish end-to-end machine code refinement.

[Tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) cover simultaneous updates,
repeated calls, ignored arguments, guards and a recursive seed.
[CLI checks](../../agda-oxide/bin/agx_test.ml) compare 4,097 valid inputs
and the next invalid one. [Measurements](../bench/history/2026_12_14_advancing/README.md)
record both the preparation overhead and the cost of the extra arithmetic.
