# Keep closed recursive constructor tails finite during readback

The [outer constructor change](2433_recursive_constants.md) made
finite observations possible. Three agda-core modules still hit the
depth limit when copying a solved argument, displaying a type or
looking for calls inside an inferred argument.

Share the exact unary constructor test between elaboration and
evaluation. For an unapplied pending call with this closed body, both
renaming and quotation can use the definition's name. There are no
local variables or metavariables inside the body to escape. Demand
still unfolds the constructor. A nonempty spine keeps its usual checks.

During termination analysis after a TERMINATING declaration, use the
existing clause member scan that inspects solutions before unfolding
them. Earlier closed definitions cannot call the current group. Keep
the original instance search terms and the capture and rewriting
fallbacks. The scan still follows potential group calls.

Agda 2.8.0 with --double-check and native tests accept the inferred
endpoint and reject a distinct constructor. The native suite also
rejects an unrelated recursive loop after the trusted declaration.
The 25 agda-core modules pass in all four modes.
See the [control measurements](../bench/history/2026_12_18_finite_recursive_readback/README.md).
