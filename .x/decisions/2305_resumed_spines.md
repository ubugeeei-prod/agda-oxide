# 2305. Retain the spine of a resumed function

Cubical Algebra.Ring.Properties reaches the module's step limit in
recPT→Ring. In lossy inference, applying another argument to a neutral
definition builds an application spine, reverses it into call order,
then often reconstructs the original spine for the retained call.
[2281](2281_stuck_spines.md) can only borrow a matching spine from a
stuck result. A completed reduction already has the necessary input.

Keep the incoming spine for a function with at most 32 arguments.
This retains the caller's exact cells even if the reduction table
returned an image for structurally equal inputs. The same worker owns
call lookup, depth checks and storage. Reading arguments still rejects
projections. A retention tick pays for the bounded length check.
Keep the ordinary charged path for longer calls, line reading,
operand capture, rewriting and all other inference modes. Pass the
resumption operation from Eval to the application loop so the engine
record and the signatures of its clients stay unchanged.

The [model](../../agda-oxide/semantics/core/eval/eval_sealed.agda)
proves the reverse traversal recovers every application step on success.
Agda 2.8.0 double-checked it and all four modes checked 70 definitions.
A native test failed on the original implementation. It checks identity,
argument order, the 32/33 boundary and exhaustion one step short in
all four modes. The release run passed 3,080 named cases in 698 suites,
formatting and lint. A further cache-hit test brought the evaluator
suite to 165 passing cases. The six allocation controls still report
80 bytes per 100,000 iterations.

The [measurements](../bench/history/2026_12_16_resumed_spines/README.md)
include both the default verdict and a separate equal-output comparison.
Why can importing the same module through Ring.BigOps still exhaust the
budget when checking it directly succeeds?
