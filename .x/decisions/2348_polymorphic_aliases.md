# 2348. Infer hidden parameters of a bare alias before insertion

Cubical.ZCohomology.Groups.Prelims defines `_⋄_ : _` by `_⋄_ = compIso`.
Checking the body against an unknown target inserted implicit arguments
and left the carrier of the isomorphism unresolved.

For a single unpatterned alias of a global in an empty context, infer
the source type first when the declaration owns the deferred target.
Keep its leading implicit or instance parameters and check the clause
as usual. The ownership condition excludes generated declarations,
including overloaded record projections. An omitted whole signature
may inhabit Setω, so use the same discarded sort as an omitted binder
domain. An explicit `Set _` still requires a finite universe.

Agda 2.8.0 and all four evaluator modes agree on nine probes covering
two carriers, universe polymorphism, a specialized alias, explicit
universe mismatches, wrong arguments and results, and a missing body
expression. Three valid probes failed before the change. The focused
test suites passed 3,125 cases. Prelims now passes the alias but later
exhausts its checking budget, so the coverage count stays unchanged.

[Measurements](../bench/history/2026_12_17_polymorphic_aliases/README.md)
include a monomorphic alias workload and two Cubical controls.
