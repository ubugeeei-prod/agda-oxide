# 2728. Constancy checks for reflected transport

A reflected primTransp must satisfy the same constancy requirement as a
written call. Check the reconstructed application after elaborating its
arguments, including in inference. Reuse the source checker so partial
applications cannot evade the condition. Keep other reflected Kan
operations unsupported until their own tests are in place.

Agda 2.8.0 and the release accept transport over an arbitrary line
on the empty face and reject the same line on the full face. A
well-typed but insufficiently applied primitive is also rejected by
the release. See the
[control](../bench/history/2026_12_19_reflected_transport/README.md).
