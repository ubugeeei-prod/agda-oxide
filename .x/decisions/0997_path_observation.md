# Select a path result before constructing the unused inputs

The [eight maps](../bench/history/2026_12_13_projected_demand/face_maps.csv)
in fillCube4 all need the same first read of a partial element. Inside
that read and on the separate replays, individual path applications can
already reduce. Keep the [shared read](0985_face_collisions.md) and
specialize the saturated application in the evaluator.

Only use this rule for a visible Path_apply primitive in an active path
context in cached or native mode, outside rewriting and operand capture.
The evaluator already has the point. Charge the primitive step. At an
endpoint evaluate the corresponding term. Otherwise evaluate the path
and use the same body rule as an ordinary application. For a neutral
path evaluate the remaining operands in their usual order. Restore the
complete spine with the original argument values and compute the blocker
from the forced point and path. Partial applications, variable runs and
other unsupported shapes keep the ordinary evaluator. Do not change
typing, proof application, face selection, overlap priority or retries.

This follows the observation and fallback discipline of the Dependent
JIT Language Specification v0.1 §§4.3–4.4, 9.4 and 14.5–14.7.
[PathEndpoints](../../agda-oxide/semantics/core/eval/eval.agda) proves that
well-formed applications with a common reduct have the same denotation,
including either endpoint and a path lambda at a variable. The
[executable tests](../../agda-oxide/semantics/core/eval/eval_test.ml) check
the actual work, neutral spines, wakeup, rollback and disabling contexts.
The model does not cover the implementation's cost or state.

[Measurements](../bench/history/2026_12_13_projected_demand/README.md)
show less work on the successful inventory. The full upstream Woset
case now reaches a much larger conversion. Profile the lifetime of
values in renaming and line opening there before enlarging any table.
The AbGroup case still needs a separate conversion analysis.
