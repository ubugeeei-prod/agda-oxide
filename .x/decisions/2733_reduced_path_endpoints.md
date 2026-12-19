# 2733. Written endpoints in reduced path goals

When reduce receives checked syntax for a path, keep the endpoint
applications while expanding the builtin path relation to PathP.
Use the same readback as restricted path reduction. If the syntax
cannot be reflected, keep the existing opaque arguments. Normalisation
is still a separate operation.

Agda 2.8.0 and the release both expose the name of a marked endpoint
and reject a path ending at the wrong Boolean. Meta.Regularity reaches
the Dual instance in its precise tactic on line 225. See the
[control](../bench/history/2026_12_19_reduced_path_endpoints/README.md).
