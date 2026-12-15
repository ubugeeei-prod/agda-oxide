# Split the evaluator by reduction rule

The former 8,234-line evaluator had one recursive group from `eval` through
`quote_spine`. Keep the entry points in [Eval](../../agda-oxide/semantics/core/eval/eval.ml).
Use the same wrapped library and separate the rules into modules with
matching tests and safe Agda specifications. Each source is at most 666
physical lines. The public entry points still accept their original
arguments, including local callbacks and unboxed results.

Keep most dependencies as direct calls. Twelve operations complete the
remaining cycles, including the call from an application back into the
evaluator. Tie these operations together in one immutable, portable record
when the module loads. It has no mutable evaluator state. Every rule
continues to receive the caller's `Term.t` with its step counter, depth,
caches and cancellation checks. Fully apply the forwarding functions.
Partial applications failed the portable closure checks in consumers
such as `Rename`. Keep the zero-allocation checks on both sides of the
new boundaries.

The wrapped implementation units need their interfaces installed. For
example, consumers of the inferred `Eval.Build` signature need its nested
module description from the operand implementation. Hiding those interfaces
with Dune's `private_modules` broke the signature compatibility probe.
The original inferred signature was checked against the new implementation
using matching compiler flags for each profile.

The [measurements](../bench/history/2026_12_15_eval_modules/README.md)
caught extra closure allocation in quotation. Preserve right-to-left
field traversal with a direct recursive helper. Skip constructing the
mapping callback when a level has no atoms. These changes reduced total
allocation across all four modes. The CLI retired more instructions on
the two successful checks. The cost of passing the recursive operations
remains a target for future measurement.

Keep [the tests split by behavior](../../agda-oxide/semantics/core/eval/eval_test.ml).
Add coverage for identity signatures, closed constructor points, interval
connections, negation and blocker selection. Agda treats `rewrite` as a
keyword inside a name, so use `eval_rewriting` for the aligned files.
The additional proofs model application order, demand reuse, field
selection, quotation reuse and rewrite outcomes. Executable checks
separately exercise the implementation.
