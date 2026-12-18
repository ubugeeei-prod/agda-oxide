# Infer projected endpoints before checking reflexivity

In `forward (eqE e) (refl _)`, checking reflexivity first can identify
two input points before the target distinguishes them. Their images
may be definitionally equal even though the points are different.

Try the target first for a pending application to a hole when the
record carries both the domain and the unknown result as its final
parameters. Require an indexed target. Keep the ordinary implicit
argument check and check both operands. This works through the
forwarding function in Equality and through a direct projection.

Agda 2.8.0 and the release checker accept the example into Unit and
reject the same proof into Bool. The seven head order cases and the
related elaboration and unification suites passed. Path-split now
checks 793 definitions in each evaluation mode.

See the [control measurements](../bench/history/2026_12_19_projection_endpoints/README.md).
