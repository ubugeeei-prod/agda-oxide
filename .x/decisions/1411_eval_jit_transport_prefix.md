# Specialize repeated transport prefixes during an inspection

[Direct Glue endpoints](1398_eval_jit_glue_endpoints.md) return a
neutral application containing the current base. The
[consumer survey and trials](../bench/history/2026_12_15_eval_jit_consumers/README.md)
found all 164,791 results in arguments to later calls. Readback and
conversion can observe that spine. A low readback count alone cannot
justify dropping it.

## Select the recurring part of conversion

A read of two unprojected transports with lambda families compares
the universe levels, the families, the faces and the bases in order.
The last operands vary even when the first two pairs recur. Observe
a **successful comparison of the first two pairs**. An ordered pair
of closures can reappear with fresh wrappers around identical code
and captures. That is when a specialized continuation can skip
instantiating and comparing the dependent types again.

Keep this in the private EvalJIT driver under the TrustedEval boundary
of `dependent-jit-language-spec-v0.1.md` §§14.5–14.7 and 22. The
specialization depends on a completed live inspection, its captured
operands, observed cost and depth. It adds no equality to the kernel.
The current evaluator supplies the generic comparison and owns the
face and base continuations. RuntimeJIT and the installed checker
have no dependency on this experiment.

## Keep the witness local

Use the [inspection protocol](1010_partial_spine_replay.md) and the
scope of [completed lambda reads](1057_lambda_inspection.md). Wait
for the inspection's existing delay. Never publish a failure. Never
reuse evidence outside the same read-only inspection. A child can
request replay in solving mode. That request stays set across both
successful and failed branches. The solving traversal starts again
from the first argument without this table.

[Transport_prefix](../../agda-oxide/jit/eval/transport_prefix.mli)
guards the binder level, ordered operands and both physical equality
shortcuts. Accept the original values, equal bare rigid or global
heads, or the same binder and code with identical environments.
A rebuilt singleton environment must contain the original operand.
Check the active scope, solution stamp, policies and flexible
scrutinee. Fixed globals, the absence of rollback and ownership of
one replay flag are driver obligations. The current operands hold
immutable values. Suspended operands would require another effect
audit.

Four rotating entries bound the lookup and the number of retained
references. Their reachable graphs may be large. Admit at most 64
ticks per read. The driver measures peak depth and reserves 256
additional frames because syntax and capture walkers can inspect
the available depth without entering a frame. A missing witness or
insufficient resources leaves the ordinary operation in charge.

## Separate observations and guard the capture policy

Sharing one observation flag disabled the existing Glue hook inside
a comparison. Separate these observations. Nested stateful evaluation
and cost-sensitive face decisions veto publication. One early version
also charged 20 ticks on 72 visits that now required nine. A failed
capture comparison can delay the next graph check. Reject changes to
the threshold during observation. Require the entire charge to stay
within one phase of that policy on observation and reuse.

## Evidence and limits

The [specification](../../agda-oxide/jit/eval/transport_prefix.agda)
proves preservation of a continuation given equal keys, a stable
read and a retained replay request. [Tests](../../agda-oxide/jit/eval/transport_prefix_test.ml)
exercise the guards, a live mismatch after a hit, the replay flag,
eviction and resource exits. The differential workload reproduced
800,822 prefix hits and 167,699 Glue hits. Proving that the implementation
and its observer always supply the modeled evidence remains open.

The Woset prefix retired 3.50% fewer instructions. The other five
roots showed small increases. Keep the driver private. Can the caller
predict a repeated comparison from the first few transport pairs,
avoid allocating any versions on the other roots and still retain
most Woset hits?
