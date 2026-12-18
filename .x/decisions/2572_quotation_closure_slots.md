# Check only captured slots for withheld syntax

A closure saves the evaluation environment, including earlier TC results
that its body never uses. Walking every cell rejected a quote of a neutral
application to a lambda even though the only withheld value came from an
unused bind of `inferType`.

Mark outer variables with the depth-aware quotation traversal, including
binder annotations. Skip the new binder at index zero and visit each marked
environment cell once per closure. The traversal charges the evaluator for
syntax and environment work. A dependent function still checks its domain.

Agda 2.8.0 accepts the closed successor example and its reflexivity proof.
The previous release build rejected it. The regression also checks that
capturing the inferred type in the argument still fails closed. The release
metaprogram suite passed 113 cases and the differential test. Equality's
Sigma-cong still stops at a projection involving an unresolved instance.
No additional package path is counted here.

See the [control measurements](../bench/history/2026_12_19_quotation_closure_slots/README.md).
