# 3067. Retain completed calls across local constructor splits

When refining a local helper, reading back its target can duplicate a
large proof in a type family. Reuse the existing readback of completed
calls for nested ordinary unique inference. Keep the original behavior
on lines, endpoints and Cubical input. The readback still checks scopes
and falls back during operand capture or rewriting.

Do other local signatures force their arguments before the split? See the
[measurements](../bench/history/2026_12_21_slice_identities/README.md).
