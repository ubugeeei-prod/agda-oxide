# 1263. Follow the filler when a split returns a path

In [Cubical.HITs.Torus.Base](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/HITs/Torus/Base.agda#L134),
the inverse law for the second presentation of the torus takes a
point and returns a path to that point. At the edge of a square it
receives a homogeneous composition. The
[constant motive rule](1117_composition_projections.md) cannot map
the split over the box because the endpoints of the result move.

## Dependence on the input

Follow Agda 2.8.0's
[createMissingHCompClause](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Coverage/Cubical.hs)
for a unary split with no extra telescope or enclosing path patterns.
For `f : (x : A) → P x` and input `hcomp {φ} u a`, use the existing
heterogeneous composition over `λ i → P (fill i)`, with sides
`λ i o → f (u i o)` and base `f a`. The filler starts at a and
ends at the input. At dimension i it composes on `φ ∨ ~ i`, using
`u (i ∧ j)` on φ and a on the other face.

[Eval.split_path_composition](../../agda-oxide/semantics/core/eval/eval.ml)
requires a visible, unindexed higher inductive type in a universe,
a first split with a path branch, and a path motive at a closed level
when opened at a fresh variable. The bare input type must itself have
a universe as its type. Check that the registered transport and
composition have matching interval primitives and verify the partial
union endpoints. Admit at most the path coordinate after the split.
Exclude projections, rewriting and operand capture. Build one fixed
filler template, entering a depth frame for the mapped call and
composition. The ordinary evaluator charges the nested operations.

[SplitPathBox](../../agda-oxide/semantics/core/eval/eval.agda) proves that
the mapped walls agree with the base at zero and with the image of the
lid at one given the filler laws. Establishing those laws for the
generated syntax and extending the rule to dependent trailing binders
remain open.

## Inferring the two squares

Once the edge computes, each use of `∙v≡∙v'` needs its second
argument inferred. When a fresh coordinate of an unknown path equals
an explicit lambda and its family at that coordinate is itself a
path, solve the original path before function eta adds another
coordinate. This retains both boundaries in the path application.
Use the [existing assignment trial](../../agda-oxide/semantics/core/unify/unify.ml)
for inversion, scope checks and endpoint comparison. A disagreement
on either edge rolls the trial back.

Restrict this additional path-valued case to ordinary unique
inference. With `--lossy-unification`, the checker also uses arguments
of retained calls before comparing their images. Solving a square
before eta can leave a separate edge unknown. In
[James.Inductive.Coherence](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/HITs/James/Inductive/Coherence.agda#L490),
reorienting a cube then loses the implicit path `pa`. Keep the
original inference order for retained calls. Combining these two
inference strategies without losing arguments remains open.

[Upstream checks, differential tests and costs](../bench/history/2026_12_14_torus_path/README.md)
