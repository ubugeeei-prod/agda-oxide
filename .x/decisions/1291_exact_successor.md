# Read the successor of a matched predecessor without a check

Primitive recursion often uses the matched value again, as in
`f (suc k) = suc k * f k`. The [unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml)
lowered each `suc k` as a checked addition. Both backends then compared
the sum with the natural limit on every loop step, although the value
already existed and fit.

Record an exact successor for each predecessor the lowering binds:

- A zero/successor split binds k = n − 1 in its successor arm. Then
  `suc k` is the scrutinee n.
- A one-seed fold binds its index k and computes `k + 1` as an internal
  index sum. A two-seed step also binds `k + 1` with successor `k + 2`.
  A live step computes at most the original input, as
  [decision 1282](1282_single_answer.md) established.

Reading `suc x` returns the recorded operand when x has one and emits
the checked addition otherwise. The visit charges do not change. In
an unselected native arm both forms produce values that the branch
select discards, and a dead successor check never reached the
failure flag. Selected results and failures are therefore unchanged.

## Evidence and scope

[ExactSuccessor](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) shows that the
checked successor of the predecessor of a scrutinee within the limit
cannot fail, and that the same holds for `suc k` and `suc (suc k)`
under the live index bounds. It reuses the existing `LiveIndex`
lemmas and does not model register allocation or Cranelift.
Agda 2.8.0 accepted the file with `--safe --without-K --no-libraries
--double-check`. Each of the four Ag2O evaluators checked 685
definitions. Weakening any of the three premises by one successor
broke a proof in a separate copy.

[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) compare a direct
successor, factorial and a two-seed step with equivalent checked
additions in both evaluators, including the boundary at the largest
natural and factorial overflow at 21. Native code must be strictly
smaller than for the checked form. The existing command and AOT
suites passed unchanged. The
[measurements](../bench/history/2026_12_14_exact_successor/README.md)
show 11.26% and 22.98% fewer instructions for linked one-seed and
older-only folds, with an identical control object.
