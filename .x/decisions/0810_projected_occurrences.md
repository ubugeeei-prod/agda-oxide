# Retry record equations that contain a projection of the unknown

The proof of `iLawfulEqTuple₃` at agda2hs
`Haskell/Law/Eq/Instances.agda:131` combines two directions of an
equality. One builds a triple and the other projects its last two
components. While inferring the endpoints, the checker encounters
`?t = (x , snd3 ?t , thd3 ?t)`. A later argument can determine
`?t` independently. The triple has `no-eta-equality`, so reconstructing
an arbitrary triple from its projections would be unsound.

When renaming a proposed solution, reject an occurrence of the same
metavariable with applications alone as before. If the spine contains
a projection, use the existing blocked exit. A projected field can
itself be a function, so inspect the outer applications and charge a
work tick for each. Assignment installs no cyclic solution. The original
constraint must still check after a later assignment.

Agda 2.8.0 with `--double-check --ignore-interfaces` agrees on the
standalone controls in `metas_test.ml`. Both orientations of the pair
equation and the applied field succeed. A different first component,
a successor around the projection, an inconsistent function field and
eta for a rigid record fail. Removing the determining argument leaves
unsolved metas. The core tests also distinguish the blocked exit from
a rigid cycle.

All nine native checks previously stopped at line 131 now succeed.
These cover `Haskell.Law`, `Haskell.Data.List`, the two Eq modules,
`Haskell.Law.Ord` and its Bool, Def, Maybe and Ordering modules.
Upstream Agda accepts Eq.Instances with `--erasure --no-projection-like
-W noUnsupportedIndexedMatch`. Adding `--double-check --ignore-interfaces`
to that package run still stops in the dependency Haskell.Law.List
at line 43 with `SplitError.UnificationStuck`. The standalone triple
reduction passes double checking with or without the explicit result type.

[Paired CLI measurements](../bench/history/2026_12_12_projected_occurrences/README.md)
use the explicit result type to allow both revisions to finish.
