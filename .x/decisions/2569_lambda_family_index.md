# Infer a blocked family index from an explicit lambda

A written lambda can require a function type before the remaining
operands determine its family index. After trying instance resolution,
use the [existing inversion probe](2562_blocked_function_index.md)
for an explicit binder. The probe commits only a checked nullary tag
when it exposes a function. Check the entire lambda at that type.

Agda 2.8.0 and the release build accept the single function branch
and reject both an ambiguous family and a body returning a universe
in place of an element. Equality's `For-iterated-equality` passes in
all four modes. Control mean user CPU changed from 0.8125 to 0.8175
seconds.

See the [control measurements](../bench/history/2026_12_19_lambda_family_index/README.md).
