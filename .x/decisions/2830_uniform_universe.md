# 2830. Retain uniform walls in universe transport

PinSn line 271 transports across a composition in Set. Its system
contains both ends of the fresh coordinate and the boundary of a
second coordinate. The [three-edge rule](0871_universe_transport.md)
only applies when no wall persists along the entire transport.

Follow Agda 2.8.0's [doHCompUKanOp](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Primitive/Cubical/HCompU.hs)
at zero transport extent. Require TRANSPPROOF, matching primitives,
a known uniform face and two total endpoints. Keep the existing
guards on rewriting and operand capture. Limit abstraction to fewer
than 4096 slots. A resource exception still aborts the check.

Transport back along the initial side. Generalized composition along
the base has a wall built from the transported side filler and a
constant wall at the opposite face. Share the transported bottom.
At the final side expand the first projection of transpProof as a
heterogeneous composition. On the uniform face use the original
element transported along the sides. On the opposite face use the
result of the base composition. The loop regression distinguishes
these two walls even when the carrier at both endpoints agrees.

The PinSn calculation now exposes a composition in the truncated
circle beneath a projected recursor. Reduction of that projection
remains open. See the
[control](../bench/history/2026_12_20_cubical_uniform_universe/README.md).
