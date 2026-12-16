# 2300. Bound a live retained call by its arguments

Opening a transport line first bounds the free variables of its
family. [2268](2268_call_bounds.md) keyed that walk by the image of a
retained call, so a second visit of the same image is free. The first
visit still forces the call and walks its whole image. In Cubical
GroupPath a quarter of the checking steps went to this walk.

A retained call applies a closed definition to its arguments. Every
free variable of its image therefore occurs in an argument. For the
live bound, walk the arguments of the call and leave the image
unforced. A call whose image is a suspended transported field keeps
the old behaviour, so an incomplete field still fails when it is
bounded, as 2268 requires. The exact bound used by independence and
closedness tests is unchanged.

The live bound may now exceed the bound of the image when the
definition ignores an argument. Its callers use it as the size of the
context in which a line is opened, or test whether a value stays below
the fresh point before capturing it whole. A larger size only adds
unused identity entries. A failed capture test falls back to reading
the value, which is the general path. Neither changes a result.

The [bounds model](../../agda-oxide/semantics/core/eval/eval_limits.agda)
states the argument bound under an explicit closedness premise. It is
a specification, not a refinement proof. The native test covers the
argument bound, an empty spine, the incomplete field and the exact
bound in all four evaluation modes.

[Measurements](../bench/history/2026_12_16_call_argument_bounds/README.md)
on the Testbox show 3.59% fewer steps on GroupPath with equal output,
no change in user CPU, and 9.00% more peak RSS there but 7.92% less on
IsomorphismTheorems. Which retained values keep GroupPath's extra
memory alive?
