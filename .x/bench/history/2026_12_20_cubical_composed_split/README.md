# Observe composed paths at higher inductive splits

The [split change](../../../decisions/2827_composed_path_split.md) on 73e404376 checks the focused circle
example in the elaboration suite. Reference, cached, native and
projection runs agree with Agda 2.8.0 on all six variants.
The release elaboration, evaluator and unification suites passed
along with the lint audit. PinSn still fails at 271 in reference
mode. No upstream module is added.

The [control](controls.tsv) uses fresh release processes from the
pinned compiler on the Apple M5 Pro with Cubical f92da774 and
the default step budget.

    ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include . Cubical/HITs/S1/Base.agda

All runs checked 86 definitions. Mean user time was 2.330 s on
73e404376 (A) and 2.315 s with the change (B). Peak RSS increased
from 321,552,384 to 321,978,368 bytes.
