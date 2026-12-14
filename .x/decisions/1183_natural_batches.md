# Evaluate a batch in private storage

The CLI used to split decimal inputs into strings and lists, call
`Nat_jit.call` once per element and format each successful value into
a temporary string. Every portable call also allocated registers.

Parse the bounded input into a single array. Count fields first to bound
the allocation and check for overflow before multiplying each decimal
prefix by ten. Require decimal digits in every field. Render directly
into one buffer only after all calls succeed.

`Nat_jit.batch` returns fresh storage. Select a backend once and keep the
portable registers within a single batch. Each block reads only earlier
definitions in its own or an enclosing block. A split writes its result
from the selected child, so a register in an unselected arm cannot leak
between calls. No mutable scratch lives on a handle. Native calls retain
the existing ABI and fail the entire batch on the first overflow.

[Tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) alternate nested cases,
check input and result ownership, observe overflow and reuse the same
handle afterward. The [measurements](../bench/history/2026_12_14_natural_cases/README.md#returning-an-array-of-results)
include validation of every result and separate handle preparation from
reuse. Choosing a backend automatically for one-shot batches remains open.
