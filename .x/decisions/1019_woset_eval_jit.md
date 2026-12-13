# Keep the Woset evaluator compiler experimental

The [first assignment trial](../bench/history/2026_12_13_woset_eval_jit/README.md)
generated and loaded native code during checking for a repeated pair of
projections. Keep the compiler in the measurement checkout. In four fresh
process pairs at the 40M step limit, code generation increased total wall
time in every pair. The same operations written directly in the evaluator
reduced wall time and allocated slightly less. The production evaluator,
its trust boundary and its default mode stay unchanged.

## What can be compiled

Apply §§1, 14.5–14.7 and 22 of *Demand-driven checking and JIT language
specification v0.1* (2026-12-12) and the [attribution rule](1014_jit_attribution.md).
Compile an internal evaluator operation over current inputs. A repeated
body identifies work that can share code across environments. It gives
no license to reuse the computed value. Keep neutral projections, blocked
applications and meta reads in the ordinary kernel. Direct native compilation
of a user definition would require admission or a checked subterm and context.

The timed experiment uses the TrustedEval model. Its recognizer, lowering,
compiler, loader and generated code would enter the logical trust boundary.
An independent run compares each selected operation with ordinary evaluation
and returns the ordinary result. This differential test supplies neither
a reduction certificate nor a proof of compiler refinement. The experiment
uses a single process-local entry, fixed diagnostic identifiers and the
pinned compiler. It cannot publish a checked solution or user program.

## Next measurements

1. Try a normal evaluator rule for the observed projection composition.
   Derive it from visible case trees, preserve implicit operand evaluation
   and test unsuccessful matches, rollback, opaque helpers, rewriting,
   depth and fuel. Recheck accepted and rejected modules before adoption.
2. Reprofile the remaining calls. Look for many distinct compositions
   whose changing slot and field sequences make a fixed implementation
   expensive. Compare against both an interpreted plan and the best
   direct implementation. Measure the full cost of identifying sites,
   guarding assumptions, compiling, publishing and retiring code.
3. Investigate the variable-bound walks separately. Even a compiled
   projection must preserve freshness. Determine which parts of a closure
   must be visited before paying to compile that traversal.

The [compact solution question](1004_woset_solution_demand.md) remains
open. Faster execution of a body still leaves the renamer constructing
and retaining the dependent term. Repeat any candidate through the whole
file before claiming a completed-check speedup.
