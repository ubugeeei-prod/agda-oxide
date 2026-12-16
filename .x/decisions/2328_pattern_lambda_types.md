# Wait for an unknown pattern lambda type

A local binding with a single clause such as `λ { i j → i }` can be
passed to a consumer with a known function type. The clause checker
reported too many arguments before seeing that use. The previous waiting
test looked for a split or projection and missed plain variables.

Defer checking when the entire expected type is still flexible. Use the
existing obligation for both the initial check and subsequent retries.
Once the type exposes its head, retain the checks for hidden domains,
absurd patterns and constructor splits. Finalization still reports an
unresolved obligation if the consumer never fixes the type.

Agda 2.8.0 and all four modes agree on the reduced positive example and
on rejecting an extra argument, a wrong result and an unconstrained
unused binding. The elaboration tests passed (1,956 named cases).
[Measurements](../bench/history/2026_12_17_pattern_lambda_types/README.md)
include the original Smith.NormalForm and two unchanged imports. Further
work on partially known telescopes should distinguish blocked domains
from genuinely excessive arguments.
