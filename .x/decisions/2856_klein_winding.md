# 2856. Compute winding through nested Glue and universe boxes

The final two winding proofs in KleinBottle.Properties use nested
universe compositions over Glue. Use Agda 2.8.0's
[eliminated Glue composition](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Primitive/Cubical/Glue.hs#L97-L139)
and the [universe rule](2854_universe_boxes.md) with a common box
filler. For Glue, fill at the side's level and map the result by the
equivalence. The adjacent specification in eval_glue.agda describes
the compatibility of the two walls.

Allow a partial face independent of the transport coordinate under
unglue at zero for a join of interval literals over nullary data.
The correction keeps both the partial system and its fibre path.
For a universe with a Glue base over such data, recognize consecutive
transports from a point and the box on a literal extent.

Repeatedly closing a nested base and reifying every captured filler
made the final proof exceed 12 GB. Keep the base under its existing
fresh binder if the same endpoint rule applies. For the two side
restrictions, preserve lambda bodies and specialize their live
environment slots. Replay a changed call with its arguments and
projections in order. A direct-mapped table reuses identical values
within one restriction. Limit work to 32768 visits, depth 128, 512
environment cells and 64 eliminations or fields per node. Unsupported
shapes return to ordinary abstraction. Cancellation and resource
exceptions propagate.

An open case is composition at Nat over a nested pair of constant
Glue and universe systems. The point can still remain under hcomp
when both systems have the same partial face. See the
[measurements](../bench/history/2026_12_20_cubical_klein_winding/README.md).
