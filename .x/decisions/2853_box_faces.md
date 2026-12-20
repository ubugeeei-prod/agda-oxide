# 2853. Transport higher inductive boxes along a boundary face

Follow Agda's [compData](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Primitive/Cubical.hs#L687-L727)
when a parameterized higher inductive box already has both
endpoints of the transport coordinate as its walls. Map the
transport over the sides and base, keeping the original extent.
The existing face-zero case and the restrictions in
[2836](2836_parameterized_walls.md) still apply. For a variable or
its complement, check that the extent covers its two endpoints
before constructing the result.

PinSn still stops at the winding computation on line 271. Which
remaining nested transports can reduce there? See the
[measurements](../bench/history/2026_12_20_cubical_box_faces/README.md).
