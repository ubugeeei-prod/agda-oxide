# Carry a single recursion budget across unary loops

Extend [the counted loop](1190_bounded_unary_loops.md) and its
[guarded exit](1215_loop_result.md) to a sequence of up to eight loops.
This allows a natural function to use several recursive results together.
Giving every loop a fresh budget would violate the per-input bound.

In all three unary targets, only the first loop may initialize fuel.
The success block of a guarded exit can jump to the next header with
the previous header's fuel parameter verbatim. The failure arm must
return. Check exact block indices and argument identities, including
the decrement on each backedge, before building Cranelift IR. The
sequence has at most 41 blocks. Limits on commands, values, arities and
the initial 4,096 reentries are unchanged. Eight is a code size policy,
independent of the number of iterations. Raising it needs evidence
about compilation cost and the existing command and value budgets.

Eleven release Rust tests passed, including verified JIT, object and
CLIF output for two and eight loops with both final exit forms. The
reader rejects a ninth loop, fuel from a stale header, a fresh constant
in a later block, altered decrements and jumps between loops outside
the specified handoff. All 19 OCaml bridge tests passed. These controls
cover the block structure. Arithmetic failure priority and the meaning
of loop results belong to the scalar compiler.
