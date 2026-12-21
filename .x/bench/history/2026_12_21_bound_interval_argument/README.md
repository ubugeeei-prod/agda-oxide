# Check independence under extra interval binders

The direct unification tests cover both orientations beneath one
or two extra binders. They reject a prefix capturing a later
variable, a repeated or reordered prefix and endpoint-only
equations. The source tests cover inferred and explicit indices,
an incorrect index and an undetermined body. Both evaluators of
the companion specification (Agda 2.8.0 with double checking
and ag2o) accept its seven definitions.

The [reference ABBA control](controls.tsv) checks the same 350
definitions of Displayed.Bifunctor with the recorded Cubical
`f92da774` dependency and default checker limits. Compare a
release at `6778bec1d` with the first interval change (ccui1)
against the same build plus this extension (ccui2). Mean user
time changed from 7.000 to 6.945 s, elapsed from 9.425 to
8.800 s and peak RSS from 426,770,432 to 426,950,656 bytes.

The isolated tests passed lint and 822 named cases.
With the applied-module change also present, a release at
`73142ed6f` passed lint, 2,435 named cases and 30 HIR cases.
The combined build at `51bacb687` passed lint and 896 cases
across expressions, unification, applied modules, metas and
definitions.
