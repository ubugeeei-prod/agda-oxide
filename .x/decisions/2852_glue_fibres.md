# 2852. Extend adjacent Glue transports on a common coordinate

After [universe transport](2851_partial_universe.md), the integer
calculation in PinSn exposes two transports through Glue. Both act
on a single coordinate and only one endpoint is total in each.

Share the generalized composition and fibre correction with
universe transport. Follow Agda 2.8.0's [doGlueKanOp](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Primitive/Cubical/Glue.hs).
Use the embedded equivalence function to map a side, extend its
partial fibre with equivProof and use the two projections in head
and eliminated position respectively.

Require a constructor or literal source, literal extents on
the same coordinate, and a nonindexed data family with at most
eight arguments independent of the transport variable. A trial
without the data guard was stopped near 20 GB RSS. Preserve
sharing when closing lines. The adjacent Agda specification
checks the boundary of the correction assuming a fibre extension
and the face law for composition.

PinSn still stops at 271. It now exposes a transport along a
nonempty face over a composition in the truncated circle. See the
[measurements](../bench/history/2026_12_20_cubical_glue_fibres/README.md).

CI run 50584171769 caught a missing companion unit suite during
proof discovery. Register a direct adjacency test in addition to
the source tests. It distinguishes head and eliminated position,
both polarities, different slots and neutral sources. The focused
native suites now pass 742 cases.
