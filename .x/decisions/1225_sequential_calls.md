# Evaluate multiple recursive applications in argument order

The unary entry can now call recursive helpers up to eight times.
The result of one call can feed another, as in `count (count n)`.
An unconditional wrapper can share its caller's instruction stream.
A conditional arm cannot start a loop, and a loop body cannot start a
different loop. Inlining either would require a different control-flow
model. Recursion inside a single loop keeps its earlier descent checks.

Discover a recursive definition when reading a self-reference. Restart
with that definition identified as a loop target. Each retry discovers
a distinct target, so the worst case is nine passes of at most 256 visits.
The final pass charges all call sites and loop bodies together. Record the
setup and reserve an answer register at each site. Assemble the stages
backwards so each has an immutable continuation. Allocate disjoint state
and scope the predecessor answer to the successor clause of its own fold.

On successful return, pass the unspent budget and value to the next
stage. The portable evaluator uses an unboxed pair. The native emitter
passes the current header's counter to the next header, following
[the bridge rule](1224_shared_loop_fuel.md). Failure skips later calls.
Zero fuel permits a final answer. An overflowing step still fails before
the fuel test, as in the single-loop implementation.

Tests cover repeated helpers, distinct helpers, nested applications,
computed seeds, first-error ordering, a base clause at zero fuel, the
eighth and ninth calls and conditional rejection. Both CLI backends and
a separately linked C host check results across the shared limit.
Agda 2.8.0 independently checked the five positive two-loop CLI values
by reflexivity. The [model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves
conservation, handoff and the 4,096 bound for metered stages. Agda and
four Ag2O evaluators accepted all 192 definitions. Relating these stages
to emitted machine code remains open.

[Control and two-loop measurements](../bench/history/2026_12_14_shared_fuel/README.md)
include preparation costs and unchanged one-loop code size.
