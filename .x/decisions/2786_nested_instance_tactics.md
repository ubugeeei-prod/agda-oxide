# 2786. Retry pending equations before nested instance tactics

A result family can depend on an instance projection. Once the projection
reduces and a pair instance matches the result, the pending comparison
can determine the first component. A nested instance tactic which reduces
the quoted component needs that comparison before it inspects the type.

Retry pending equations immediately before running the chosen binder
tactic. Keep the speculative search guard and ordinary witness and result
checks. Retrying after every instance selection changed ambiguity in
`Foundations.Isomorphism` at line 145, so leave selections without tactics
alone.

The regression in `instances_order_test.ml` uses a Boolean index obtained
from an instance field. Agda 2.8.0 and Ag2O accept the Boolean carrier
and reject the unit carrier with the tactic's `expected Bool` diagnostic.
Before the change the positive case encountered a withheld reflection.
See the [package run and control](../bench/history/2026_12_19_cubical_mini_strict_orders/README.md).
