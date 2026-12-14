# Specialize repeated endpoint Glue openings in EvalJIT

[Argument use](1392_eval_jit_argument_use.md) removed cheap reads.
The next Woset survey measured inclusive work in solved applications.
Five sites opened equivalent families over the same live operands.
Several distinct applications consumed the resulting Glue type through
the same partial union. The transported value still depended on the
current base. Sharing that value would also change physical identity
at later charged comparisons.

Keep [two guarded openings](../../agda-oxide/jit/eval/glue.mli) within
a single conversion or operand evaluation. The observations establish
which branch bodies and input slots suffice. Resolve the level and type
from the same live operands. A hit omits the application at the fresh
point, forcing and classification of the resulting type. It runs the
ordinary branch selection, forward projection, transport and centre
projection on fresh bindings. Extract only these common operations
into the evaluator. Keep observation and dispatch in a private checker.
The rule has no module names, meta numbers or architecture tests.

## Trust and resources

Follow `dependent-jit-language-spec-v0.1.md` §§14.3–14.7 and 22.
Use interpreted specialization under TrustedEval. The observing driver
and its effect exclusions are part of the trusted path. No machine code
is requested. RuntimeJIT still starts from a checked program.

Require the ordinary record-cache miss and fresh bound on each visit.
Bound traversal can itself change the next cost. Disqualify an opening
that consults a nested line or variable-bound cache, promotes a Boolean
family, discovers demand sites or records a flexible scrutinee. Preserve
the solution and global discipline of `Eval.with_record_lines`. A trial
under a different solution stamp cannot publish. Never carry a plan
across scope exit, exception or fork.

Compare at most two guarded sources. Bound their syntax and captures,
reject sharing-sensitive operand syntax and compare every operand by
identity. Only a completed, effect-free prefix has a reusable charge.
Less fuel or depth headroom requests the original opening. After the
charge all failures propagate from the residual computation. The current
[operand representation](1353_operand_type.md) holds immutable values.
Introducing suspended cells would require a new effect audit before
enabling this driver.

## Evidence and next question

[Measurements](../bench/history/2026_12_15_eval_jit_glue/README.md)
justify a second entry for interleaved consumers. Four entries gave no
further hits in the pilot. The final Woset run removed 128,544 line
constructions. The checker still exhausted its step allowance. Other
roots saw at most 1,062 hits apiece. Keep the installed checker unchanged
apart from the shared helpers. Could a cheap observation of repeated
endpoint structure identify profitable scopes before retaining any
captures on workloads with few hits?

The [Agda model](../../agda-oxide/jit/eval/glue.agda) assumes exact
slot agreement and a chargeable prefix. It proves continuation agreement
under those assumptions. [Native tests](../../agda-oxide/jit/eval/glue_test.ml)
and live differential checks exercise the recognition and driver.
An end-to-end refinement proof remains open.
