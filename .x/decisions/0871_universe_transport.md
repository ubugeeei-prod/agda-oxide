# Transport across both endpoints of a universe composition

Cubical v0.9 `Data.Bool.Properties` line 241 compares transport along
a composite path with the composite of two exclusive-or functions.
The line at a fresh point is a homogeneous composition in Set on the
join of that point and its complement.

Follow Agda 2.8.0's
[doHCompUKanOp](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Primitive/Cubical/HCompU.hs)
and the embedded
[transpProof](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/data/lib/prim/Agda/Builtin/Cubical/HCompU.agda).
No face holds uniformly along the fresh dimension. At zero transport
extent the source is unglued by backwards transport along the left edge.
The base composition is transport along the base line. The first projection
of the proof at the target reduces to forward transport along the right
edge. Use the checked transport operation for all three steps, even on
a constant family with an abstract carrier.

Require the embedded TRANSPPROOF binding and preserve its availability
in evaluator forks. Share the endpoint test and line abstraction with
Glue. Other extents, other faces and an unknown universe remain stuck.

Agda and agx accept the three abstract paths in `elab_test.ml`, reject a
different middle path and reject the equality without the required
binding. The Bool module now reaches its unrelated `DecΠBool` clause
on line 386. See the [paired comparison](../bench/history/2026_12_12_universe_transport/README.md).
