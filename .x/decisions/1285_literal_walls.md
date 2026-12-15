# Compose numerals and successors over any system

`Cubical.Experiments.ZCohomologyOld.Properties` at
[f92da774](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Experiments/ZCohomologyOld/Properties.agda#L207)
compares `ΩKn+1→Kn 2 refl` with `0ₖ 2` at 206:34. The left side
transports along `hLevelTrunc (p i)` where `p = refl ∙∙ refl ∙∙ sym refl`
at the numeral 4. [Decision 1153](1153_sequential_colimit.md) peeled
a successor only from a `suc` constructor on the two faces of one
variable. It left numerals and other systems outside, so
`hcomp {Nat} (doubleComp-faces …) 4` stayed stuck.

## Follow compData

`compData` in Agda 2.8.0's
[Primitive/Cubical.hs](../fixtures/git/agda/src/full/Agda/TypeChecking/Primitive/Cubical.hs)
reads every component of the system through `allComponentsBack`. With
a literal base it returns the base when every component is the same
literal. With a constructor base it reads each wall through
`constrForm` and composes the arguments when every component has that
head. Neither rule restricts the face.

The evaluator stores every closed numeral as a literal, so Agda's
distinction between a written `1` and a computed `suc zero` is absent
here. Reducing only the literal form broke the sequential colimit.
At `Cubical/HITs/SequentialColimit/Properties.agda:127` one side's
family reduced through `+-comm 0 1`, while the other remained a
composition over `(i ∨ ~ j) ∨ (~ i ∧ j)` that the two-sided rule did
not peel. Treat both forms uniformly.

In [the evaluator](../../agda-oxide/semantics/core/eval/eval.ml) a literal
base whose walls all read the same literal is returned. Otherwise a
base that is `suc` or a nonzero literal is peeled. Open the wall at a
fresh coordinate above every live capture and every face variable,
then descend through nested primitive partial unions. Each leaf, read
at a fresh proof, must be `suc` or a nonzero literal. Keep each union
prefix and the original extent, and compose the predecessors over the
predecessor of the base. Charge a step per node, enter a depth frame
per union and charge for rebuilding the environment. Anything else
keeps the original stuck composition. No solution is assigned.
Endpoint evaluation still comes first, and the rule stays off during
operand capture and user rewriting.

A leaf is read without its face constraint. If it exposes a head or a
literal there, it has the same one on every component it covers. A
leaf that needs the constraint to reduce stays stuck, so the rule can
miss reductions Agda performs but cannot invent one.

## Proofs and tests

The [LiteralWalls model](../../agda-oxide/semantics/core/eval/eval.agda)
proves the leaf check exact. Every leaf reads `n` if and only if every
component of the union tree does. The SuccessorWall slot bounds now
take the face bound instead of a single extent variable. Both fresh
slots stay above every face variable and every live capture.

[Source tests](../../agda-oxide/semantics/elab/driver/elab_test.ml) accept
literal walls on both faces, a successor base with literal walls, a
three-face literal system, a single-face successor system and a
three-face successor system. Each has a rejected variant with an
arbitrary loop in one position. Agda 2.8.0 with `--no-libraries
--double-check` agreed on all eleven sources. The previous build
rejected the single-face and three-face successor cases that Agda accepts.

## Open question

`Properties` still stops at 206:34. The residual now transports
along `HubAndSpoke (Σ (Susp S¹) …) 3` over an argument that is itself
a transport in Freudenthal's `Code`. That needs a separate rule.
