# 2722. Compare dependent pair methods under an eliminator

A method specialized to pairs can leave an equation between
`P (fst z) (snd z)` and a type mentioning the whole z, ahead of its
carrier universe equation. The latter can already be classified by
[the existing overlap check](2651_function_carrier_overlap.md). The
former must be accounted for before ranking the candidates.

Test the new equation on its own under a rollback point. Require
the two projections of the newest variable and a family created by
this candidate. Use the existing stuck family solver, check the
original equation by conversion and require the only assignment
to be that family. Retain the original equations for commit. Keep
all existing checks on the remaining level equations.

The previous release build left the dependent Box example stuck.
Agda 2.8.0 and the revised checker accept it, reject the wrong
second argument and reject the ambiguous variant without overlap.
Changing the order of local definitions was unnecessary.

See the [package checks](../bench/history/2026_12_19_cubical_mini_dependent_pairs/README.md).
The remaining Prelude imports include an open argument in
Logic.Omniscience and a fatal warning check in Structures.Base.
