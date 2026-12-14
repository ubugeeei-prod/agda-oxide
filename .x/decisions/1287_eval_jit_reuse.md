# Share a live input test for repeated EvalJIT level maxima

The [Woset recording](../bench/history/2026_12_14_eval_jit_reuse/README.md)
has two adjacent maxima in its most frequent body with level operations.
They use the same two input slots. On the longer prefix the slots refer
to the same bare rigid on 3,206,441 entries and a different combination
on 20,932 entries. A checked solution identifies the primitive and its
operands. Whether the inputs alias is known only at evaluation time.

Following *Demand-driven checking and JIT language specification v0.1*
§§14.6–14.7 and [the attribution rule](1014_jit_attribution.md), keep
this specialization in the [checker JIT](../../agda-oxide/semantics/jit/eval/README.md).
Keep the recording hooks, native loader, workload identifiers and
instruction prices in the experiment. The installed checker, its trust
settings and compilation of user programs stay unchanged.

## Share a test within one activation

Start with a guarded straight-line body over immutable inputs. Retain
only identifiers of bare rigids from one observed environment. Matching
identifiers justify *trying* a guard. Check the live inputs for both
physical identity and the shape `VRigid (_, [])`. Bind the boolean at
the first use of the pair and discard it when the body returns. Retain
the enclosing solution, helper, rewriting, depth and input checks.

For a hit, forcing both inputs is inert. The singleton atoms at offset
zero overlap and merge. Both comparisons take the identity branch and
the result is the left input with unchanged fuel. For separate blocks
with the same identifier, the two comparisons still cost two ticks.
Run every missed maximum in order at its own depth, even after a
previous miss on the same pair. This preserves the exhaustion point.
The [earlier result cache experiment](1268_eval_jit_paths.md) showed
why replaying a previous fuel cost would be unsafe.

The [Agda fragment](../../agda-oxide/semantics/jit/eval/rigid_maximum.agda)
proves the two-comparison model for equal bare identifiers, including
repeated uses separated by a fuel change. The native tests exercise the
actual evaluator and limits. The sampled differential experiment compares
the plan and generated code with ordinary evaluation. The native
performance trial uses TrustedEval. Implementation refinement and
CertificateEval remain open.

## Charge one guard for all its uses

Extend [schedule pricing](1285_eval_jit_schedules.md) to one unordered
pair in a single body. Each use keeps its original operand order.
Collect the group before asking a borrowed callback whether its total
benefit covers its fee. Admit or reject the whole group. Each call
computes its own booleans. This policy assumes one
common test, a fixed setup cost and positive marginal savings per use.
It does not optimize a global capacity constraint across bodies.

For `n` instructions and `a` slots, allocate a triangular row only
when a promising pair first touches it. If `s` cells are initialized,
planning costs O(n + a + s) time and storage, excluding callback work.
Here `n ≤ 512`, `a ≤ 32`, and `s ≤ 528`. A repeated pair adds
constant work per use. Emitted code tests each admitted pair once and
uses a direct boolean at each occurrence. Adding unrelated rules
introduces no new search at a maximum.

## Adoption

Keep the planner and emitter available for further experiments. The
four accepted guards cover six operations. The long prefix predicts
6,886,938 folds and saves 1.27 GB of cumulative allocation. The
most frequent guard alone saves 1.18 GB. Each successful maximum
in the isolated pair saves 184 bytes and an estimated 476–505
instructions. The combined checker and compiler counts for four
guards changed by +1.22% and −1.30% in opposite orders. They rose
in both orders for one guard. We cannot infer a whole-run speedup.
Keep the numerical prices provisional and leave automatic activation
disabled.

Next isolate the contribution of collection and code generation to the
whole-process counts. A second candidate is the 4,044,138 observed
successors of bare rigids. A successor needs its own result, so the
identity argument for maxima cannot be reused there. Check allocation
identity, fuel and fallback separately before specializing it.
