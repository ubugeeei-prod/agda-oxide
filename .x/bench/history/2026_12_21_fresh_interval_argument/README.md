# Prune an interval input forced to be constant

The source controls agree with Agda 2.8.0 on dependent
inference and three underdetermined paths. Exercise both
orientations and both registered endpoints. Reject an equation
involving only the endpoints, changed or repeated prefix
arguments, unregistered constants, frozen metas and written
variables. The companion specification checks six definitions
with Agda double checking and the release checker.

In the [reference ABBA control](controls.tsv), use the release
at `6778bec1d` (cc212) and the isolated change (ccui1) on
Cubical Categorical Logic with Cubical `f92da774`, one job,
compact diagnostics and the default limits. Monad.Kleisli
checks 25 definitions in both builds. Mean user time changed
from 8.860 to 8.845 s, elapsed from 10.660 to 10.725 s and
peak RSS from 424,198,144 to 423,428,096 bytes.

Lint and 2,428 named cases passed on the combined build after
`2d8ec9122`. All 30 accepted module system HIRs matched and
the four evaluators checked 464 definitions in TypeTopology's
CharacterizationOfCompactLocales. After integration with
`04bc4a531`, lint and 564 cases in the unification and
metavariable suites passed.
