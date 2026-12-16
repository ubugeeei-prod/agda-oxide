# Compare checked path lambdas at the endpoint type

The two terms at an endpoint can apply the same extension to different
partial elements over the empty face. Their equality requires the type
of the extension's argument. Follow the existing clause boundary rule
in `clauses_reachable_rows.ml`. First try ordinary conversion. Undo a
failed attempt before trying typed argument conversion with the local
variable types and the family instantiated at the current endpoint.
Propagate exhaustion. This does not identify two different extensions.

An explicit absurd lambda inside a signature or an opaque right-hand
side is an expression. Mark its empty parentheses as such during
warning preflight. Its domain still needs an emptiness check.

[Controls and costs](../bench/history/2026_12_16_path_and_accessibility/README.md)
include an unsolved implicit partial element that still blocks a valid
opaque signature. In Mini HLevel.Base this change advances the failure
from the path boundary to an overlap directive.
