# Compose and transport a suspension edge

The [sphere multiplication proof](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/HITs/Sn/Multiplication.agda#L157)
uses a meridian at both `i` and `~ i`. After the
[tagged pair split](2119_tagged_pair_composition.md), the two sides of
the boundary still differed in an argument discarded by a suspension map.
The map could only compute after exposing the composition and transporting
its base and walls.

Use two bounded reductions, following Agda 2.8.0.

- [The generated split clause](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Coverage/Cubical.hs#L896-L1141)
  uses heterogeneous composition even for a constant motive. For a split
  into another instance of the same suspension, map over the sides and
  base and reuse the evaluator's `primComp` computation. It retains the
  transports that an outer split can observe. Keep at most 32 preceding
  arguments and require the result telescope to end in a universe.
- [The generated transport clause](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Rules/Data.hs#L445-L546)
  builds a homogeneous composition around the constructor with its
  transported payload. For a coordinate `j`, put the first point on
  `~ j` and the second on `j`. The transport face is empty for `j = i`
  at extent zero. For `j = ~ i` at extent `i`, the old edge on the extra
  face coincides with the first point because `i = i1` implies `j = i0`.
  An unrelated extent would require retaining an additional wall.
  Require a constant datatype line and leave that case stuck.

Both rules require a defined nonindexed datatype with one or two
parameters, two distinct nullary points and one interval constructor
whose sole relevant field is the last type parameter. Rewriting, operand
capture and nonunique inference keep the previous behavior. An earlier
trial mapped general parameterized splits and broke conversion on a
reflexive loop. The existing loop test passes with the restricted rule.
A remaining question is how to compare the extra walls for arbitrary
extents without expanding a nested filler repeatedly.

[Original module, controls and measurement](../bench/history/2026_12_16_suspension_edge/README.md)
