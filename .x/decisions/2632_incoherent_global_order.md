# Compare incoherent globals by declaration order within each module

The pinned Agda checker takes the first candidate when all survivors
are incoherent. Its global candidates come from an ordered set of
qualified names. The order compares name identifiers, whose primary
component is local to each module. See `getScopeDefs` and
`resolveInstanceOverlap` in `Agda.TypeChecking.InstanceArguments`,
`Ord QName` in `Agda.Syntax.Abstract.Name` and `NameId` in
`Agda.Syntax.Common`.

Our session numbers definitions across imports. Subtract earlier import
ranges when recording an incoherent declaration, charging each range.
Compare these positions only in the all-incoherent case. Local evidence
keeps priority and ties retain encounter order. This approximates the
upstream order. Agda also numbers other names and uses a module hash
to break ties. Exact ordering in those cases remains open.

Agda 2.8.0 with `--double-check` selects the same Boolean in both
import orders of the two-module regression. The old checker chose the
other Boolean when the later declaration was loaded first. The new
checker passes both orders and rejects a proof of the opposite result.
All 138 instance and 16 interface cases passed. Cubical Mini's
`Data/Nat/Path.agda` checks in all four modes and with Agda 2.8.0.
The control spans intervening changes to main.

See the [control measurements](../bench/history/2026_12_19_incoherent_global_order/README.md).
