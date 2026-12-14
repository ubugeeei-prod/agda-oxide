# Resume the entry after a bounded recursive call

A call like `suc (down n)` previously failed during loop reconstruction.
Read the one-clause entry in ordinary argument order. At the direct
application of the recursive helper, keep the instructions emitted so
far as setup and reserve a slot for the answer. Continue reading the
entry with that operand. Keep the setup, loop and remaining instructions
in disjoint registers. The original input and any earlier results stay
available. When the answer itself is returned, release the unused slot
and keep the original four-block shape.

The entry has no split around the call. Require a single application
owned by the entry. Calls underneath another function's split must not
be lifted out of a branch. A second recursive call would require another
loop and a policy for sharing fuel. Reject it for now. Every expression
still passes through the bounded scalar reader.

Extend [decision 1190](1190_bounded_unary_loops.md) with one optional
branch at the exit, targeting exactly two parameterless terminal blocks
in order. Both must return. The sole backedge and its fuel check are
unchanged. Return the original error if the loop failed or requested
a repeat without fuel. On success, bind the answer and run the remaining
instructions once. The portable evaluator makes the same decision.

The [Agda model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) composes dispatch
with the existing tail and primitive recursion laws, assuming the
supplied trace for the rest of the entry. It does not prove the
instruction reader or machine code correct. The Rust tests alter the
terminal targets and attempt another backedge. OCaml tests cover
ignored outputs, repeated calls, operand order, reuse and both errors.
CLI tests exercise linked host objects and executables.
[Measurements](../bench/history/2026_12_14_loop_result/README.md)
include preparation overhead on the direct path.
