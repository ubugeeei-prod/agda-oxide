# Compose a higher inductive split in a tagged pair

[Sn multiplication](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/HITs/Sn/Multiplication.agda#L157)
applies `SuspL→Susp⋀` to `inr (box , false)`. The split on `box` occurs
under the unary constructor and the pair. Looking for a split on the
last argument alone left this call stuck.

Follow [Agda's generated hcomp clause](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Coverage/Cubical.hs#L896-L1141)
for a constant motive and a second field whose backwards transport
computes to the identity. The [evaluator](../../agda-oxide/semantics/core/eval/eval_clauses.ml)
reads the function and constructor telescopes and checks the three
splits on the actual constructor branches. Require a relevant binary
eta record, the expected variable aliases, no index refinements and a
path branch in the final split. Bound the leading arguments and each
type parameter list to 32. Keep the ordinary stuck call on a miss.
Disable this rule during rewriting, operand capture and lossy inference.

The second field follows a constant family returning a closed datatype
with no parameters or indices. A generic second field would require its
own transport. Rebuild the tagged pair around both the base and the
walls, then apply the function with its original arguments. Keep
heterogeneous composition at the resulting type. Its parameters can
force transport even along a constant line.

[Seven controls](../../agda-oxide/semantics/elab/driver/elab_composition_and_split_test.ml)
agree with Agda 2.8.0. A separate example using the original
`SuspL→Susp⋀` now checks. The full module still stops at 157:5.
The next question is how to transport the meridian in the mapped
composition before applying the suspension map.

[Replays and costs](../bench/history/2026_12_16_tagged_pair_composition/README.md)
