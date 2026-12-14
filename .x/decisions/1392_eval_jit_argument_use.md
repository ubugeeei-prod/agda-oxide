# Propagate a guarded use of one evaluator argument

Keep [one version per observed slot plan](../../agda-oxide/semantics/jit/eval/README.md#observe-the-producer-of-one-argument)
in the private EvalJIT experiment. This is the single-successor trial
from [the execution study](1389_eval_jit_execution.md). It follows
`dependent-jit-language-spec-v0.1.md` §§14.5–14.7 and 22. Version
selection and machine code generation remain independent.

A profile has nine counters for producer and consumer combinations.
Count identical callees separately. Closing the window takes at most
65,536 attempts including site misses. The profiler performs bounded
slot lookups and reads tags without allocating or forcing. Publish
the nonallocation contract on the two existing slot readers. Keep
the ordinary evaluator's behavior unchanged.

Only a strict majority with positive incremental value can win.
The caller supplies costs against the existing interpreted schedule.
Site validity still depends on solution identity, arity, evaluation
mode and the current opening. The live lambda determines whether
its argument is forwarded or discarded. Recheck on every invocation.
A constant result permits dropping a pure slot read or neutral
extension. A flexible, blocked or reducible head still needs the
original application. Preserve the depth check even for identity.
Fallback never repeats a completed application. Sharing generated
code requires the same version as well as the same inputs.

[Woset measurements](../bench/history/2026_12_15_eval_jit_edges/README.md)
found many dead reads but no removable inner spine in the observation
window. Saving about 74 instructions at each sampled direct site
was too small to show an aggregate improvement. The median compiler
bill alone was 938M instructions. Keep the installed checker unchanged
and defer copy-and-patch. Would a producer with several dependent
consumers expose more removable construction?

The [safe Agda model](../../agda-oxide/semantics/jit/eval/eval_jit.agda)
assumes a faithful classification of pure producers and live consumers.
It proves dispatch agreement in that model. Differential tests cover
the implementation and its generated code, including blocker wakeup,
fuel, depth, rollback and changed captures. Private direct execution
uses TrustedEval. RuntimeJIT receives no new authority or threshold.
