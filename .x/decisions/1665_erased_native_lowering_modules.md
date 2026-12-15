# Separate erased lowering state and loop schedules

The erased native front end lowers expressions and statements and admits
the final unary plan. The lowering state holds registers, pending calls,
and the compilation budgets. The loop module uses the statement lowering
operation to compile tail loops and one- and two-seed folds in the same
state. Each file is at most 589 lines.

All 20 erased front-end cases still run in one executable. The generated
object and CLIF bytes match for the same arena and wide-record cases in
decision 1625. JIT results and arena, recursion, and 63-word limits also
agree. Across 17 alternating CPU-time pairs per artifact and workload,
the paired medians moved by −0.413 ms to +0.323 ms.

Pinned Agda 2.8.0 and all four Ag2O evaluator modes accept the three proof
modules. The install rule carries the word and loop proofs that the
original specification module re-exports.
