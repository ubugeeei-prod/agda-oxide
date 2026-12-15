# Transport Glue along one uniform face

The [Klein bottle winding computation](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/HITs/KleinBottle/Properties.agda#L198-L205)
needs a Glue family whose final face is total while one outer literal
holds along the entire line. In the [reduced example](../bench/history/2026_12_14_cubical_blockers/README.md#hitskleinbottleproperties),
the face at `j = i0` is `i ∨ ~ i`. Quantifying over `j` leaves `i`.
Dropping this common face would discard part of the system.

Use Agda's [generalized composition](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Primitive/Cubical/Glue.hs#L46-L76)
and [transport rule](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Primitive/Cubical/Glue.hs#L142-L255)
in the [evaluator](../../agda-oxide/semantics/core/eval/eval.ml) when the
transport extent is zero or the common literal. Require a checked
glue constructor, closed unparameterized data types at the base and
final side, fixed levels, and a constant equivalence and side after
restriction to the literal. Keep the transport neutral when these
checks fail or when operand capture or rewriting is active. Bound each
new environment to fewer than 4096 slots and charge the existing fuel
for traversals. Resource exceptions propagate.

On the common face, the element and its image stay fixed. Compose the
image over the literal and its complement. Then take the first field
of the [fibre extension](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/data/lib/prim/Agda/Builtin/Cubical/Equiv.agda#L37-L51).
Its wall follows the contraction to the restricted element on the
literal and stays at the centre on the opposite face. A type consisting
only of nullary point constructors allows a common point to reduce
directly. A higher inductive type can retain both compositions even
with constant input.

The [tests](../../agda-oxide/semantics/elab/driver/elab_test.ml) distinguish
those two computations and exercise a Boolean negation equivalence. [Measurements](../bench/history/2026_12_14_uniform_glue/README.md)
cover the original failure and an unchanged prefix. Transport through
the universe composition in the next winding computation remains open.
