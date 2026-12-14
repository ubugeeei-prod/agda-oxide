# Compile a structurally decreasing natural call as a bounded loop

A runtime input can change the number of calls. Compile the entry once
and use the [bounded unary loop](1190_bounded_unary_loops.md) for native
JIT execution and host objects. Keep the same argument order and fuel
in the portable interpreter. Preserve the single-block path for programs
without recursion.

## Admission

Try the ordinary 256-visit traversal. At the first self reference,
restart once with that function as the loop target. Each pass has the
same cap. The second traversal must check the entire program including
both sides of every split. Only a unary recursive entry or its direct
tail call to an earlier recursive helper qualifies. Other calls still
require an earlier definition. This excludes mutual recursion, an
unbounded chain of retries and recursion inside an argument.

A backedge must be the entire right-hand side of a clause. Associate each
predecessor register with its scrutinee at the split that creates it.
Intersect the positions with a strict predecessor chain back to their
own formal register across all backedges. Require a nonempty intersection.
The register numbers are unique across arms and every chain points to
an older binding. Reading an alias or inlining an identity preserves that
evidence. An arbitrary subtraction does not. The runtime guard remains
independent of this argument and any source termination pragma.

## State and exit values

Reserve one header parameter for fuel and up to 63 for the current
arguments. The setup computes every initial value once. The portable
path stages all new arguments in disjoint slots before copying them
back. Each input owns its initial fuel. Reusing the registers cannot
expose stale state because setup and every taken path overwrite their
outputs before reading them.

Native code computes both arms with total arithmetic. It selects the
result and overflow flag together. At a split with two recursive arms
it also selects each next argument. At a split with one recursive arm
the next tuple is live only on that arm. A valid result is nonnegative,
so a result word of −1 without overflow can represent a request to
repeat. Take the backedge only with a valid request and positive fuel.
After 4,096 such calls the final step can still return a result. A
further request maps to −2 on exit. Failure in the selected arithmetic
or invalid input forces all bits to one, even on the last step. Both
CLIs buffer a batch until every input succeeds.

The [model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves agreement for
any step and register producer with one-step agreement, and for a
concrete encoding of arbitrary steps. The model abstracts the machine
word sentinel, register allocation, calling convention and emitted
machine code. [Tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) exercise
simultaneous updates, nested tail calls, failure precedence and
exhaustion. The [CLI tests](../../agda-oxide/bin/agx_test.ml) compare
the linked C entry with an independent sum for every input from 0
through 4,096. Handling a recursive result used by a continuation
would need a separate bounded representation.

[Measurements](../bench/history/2026_12_14_tail_calls/README.md)
