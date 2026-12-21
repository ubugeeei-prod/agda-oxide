# Limit collisions in long erasure checks

The alternating pair example in metas_erasure_test constructs many
distinct nodes with the same short hash prefix. A child can displace
the next sibling's entry on every descent. This also affects inferred
solutions in Equality's Modality.Basics.

Start with the single probe from [3310](3310_sibling_erasure_checks.md).
After 262144 visits, inspect a longer bounded prefix and use the same
8192 slots as 1024 buckets of eight entries. Search newest first.
A lookup spanning the transition may still publish to one slot. Every
hit requires the same identity and scope checks, regardless of how an
entry was placed. Charge the usual visit and depth check on every hit.
No entry survives the solution that created it.

The new test checks an alternating graph and rejects an erased final
argument. The reduced 22-layer control passes Agda 2.8.0 with double
checking. Does the wider lookup help other large solution checks?

See the [control measurements](../bench/history/2026_12_21_long_erasure_walks/README.md).
