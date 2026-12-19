# 2833. Project types from parameterized recursors over compositions

The code family for truncated paths in PinSn projects the first
field of a recursor into a pair of a type and its level evidence.
The recursor takes seven arguments before the composition. The
projection rule recognized only the case without parameters.

Reuse the [composition split](2829_split_domain.md) with the earlier
arguments held fixed. Check up to 32 ordinary applications and decline
a projected prefix. Inspect the result of a retained call to expose
the composition. Preserve the identity cast trial and the usual
datatype, path branch, record projection and independence guards.
A projected universe has the same successor level as a direct
universe result. The second field may depend on the first.

The computation at 271 now exposes a universe composition on the
join of both endpoints and their meet. This still fails to reduce. See the
[control](../bench/history/2026_12_20_cubical_projected_recursor/README.md).
