# Keep nested Glue segments experimental

Reprice the next EvalJIT rule after [bound sharing](2160_bound_queues.md),
[private searches](1942_private_transport_bounds.md) and existing
Glue shortcuts. The whole opening can enter other families and
update shared bounds. Specialize the projection sequence up to those
calls, let the evaluator run them, then guard the observed partial
function again before fusing its pair with the consumer. Retain one
plan per record-line scope. A rebuilt family can supply different
slots, so rematch current operands and keep both field evaluations.
No result from the nested calls is cached.

In the [experiment](../bench/history/2026_12_16_glue_segments/README.md)
the preceding rules reduce eligible visits from 135,829 to 14,845
on the 100M Simulation prefix. They leave all 2,369 fusions available.
Even at 600M, 15,526 fusions fall short of the 16,239 needed under
the [residual price](1448_residual_admission.md). The independent
instruction comparison also finds no gain. Keep the rule and its
differential checks in the benchmark only. Adding a permanent test
on the evaluator path would charge workloads with no useful hits.

This is a TrustedEval experiment under sections 14.5 through 14.7
and 22.4 of the dependent JIT language specification v0.1. RuntimeJIT
and the installed checking pipeline are unchanged by this experiment.
Can an existing opening dispatch identify the blocked receiver
without an extra family scan? Reconsider it only with the cost of
dispatch and current guards included, and with comparable resource
failures.
