# 2798. Transparent lets in abstract signatures

Agda-unimath defines `max=_` locally in the public type of the abstract
`eq-one-of-four-max-Total-Order`. At line 319 in
`order-theory/closed-intervals-total-orders.lagda.md`, its caller needs
the equality to pass a proof to transport. Sealing the alias hid the
equality even though the type is public.

Elaborate shadowing let declarations transparently when checking a
signature under abstract sealing with abstract unfolding disabled.
Restore sealing before the continuation, including on failure. Leave
the unfolding policy and previously sealed declarations unchanged.

Agda 2.8.0 and the release checker accept the inferred and explicitly
typed equality sections. Both reject a different endpoint, reduction of
the abstract function and reduction through an alias of a sealed value.
The inferred case failed before this change. See the
[control](../bench/history/2026_12_19_unimath_interval_lets/README.md).
