# Follow field copies through module applications

In the logical relation reflexivity proof a local open binds a field
of an already applied module. The [direct check](1911_opened_projections.md)
compared its immediate predecessor with the original projection and
lost the decrease supplied by the surrounding constructor pattern.

Follow strictly earlier copies with the same recorded projection until
the original field is reached, charging a step per intervening copy.
A sealed intermediary or an already bound receiver stops traversal.
Keep the canonical field, relevance, coinduction and rigid receiver
checks. No application or projection introduces a decrease.

Agda 2.8.0 and all four evaluators agree on fourteen controls, including
four previously rejected applications and six negative cases. Reusing
the parent, rebuilding it and computing a receiver that returns the
parent still fail termination. See the [root replay and two timing
series](../bench/history/2026_12_15_copied_fields/README.md).
