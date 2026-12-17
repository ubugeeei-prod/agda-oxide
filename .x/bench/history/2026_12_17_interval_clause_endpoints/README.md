# Endpoints of paths defined by interval clauses

[Decision 2366](../../../decisions/2366_interval_clause_endpoints.md)
selects the endpoint of a stuck call whose argument is `i0` or `i1` at
a path coordinate of the definition's type.

The [runs](runs.tsv) compare base (985601ef5) and endpoints
(the change) on Cubical f92da774 in ABBA order. Each process ran
`ag2o check --jobs 1 --include . --diagnostics compact FILE` under
`/usr/bin/time -f "%U %M"` from the Cubical root, on a 32-vCPU Blacksmith
Testbox with the pinned release toolchain. Outputs matched exactly.

Mean user seconds changed by +1.5% for ZCohomology/Base and −0.9% for
HITs/S1/Properties. Peak RSS changed by +1.4% and −1.1%. Two runs per
build cannot separate these from noise. An earlier local build that
allocated a closure on every stuck call retired 0.8% more instructions
on both modules. The scan of the arguments no longer allocates, and the
type is read only when an argument is an endpoint constant.

Polynomials/UnivariateList/Base now checks 92 definitions. Its dependent
UnivariateList/Properties fails at 79:3 on an unsupported match on a
higher inductive type.
