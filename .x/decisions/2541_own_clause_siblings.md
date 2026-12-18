# Check the written constructor before specializing sibling cases

In MLTT.Consequences the last clause matches conv. Trying N-wf at
the same general indices is undecidable. Abandoning the isolated clause
check means earlier clauses first specialize the neutral term into rec
or application. That loses the evidence for the implicit argument of
the recursive call.

During isolated checking only, ignore an undecided sibling outside the
written constructor candidates at that exact slot and token. Keep the
ordinary decision for the selected constructor. The complete coverage
pass still checks every case. Leave absurd, erased runtime splits and
higher inductive cases unchanged.

Agda and agda-oxide accept the reduced embedding example, reject a missing
base clause and reject returning a typing witness as a natural number.
The pinned MLTT.Consequences now checks 368 definitions. This does not
assume injectivity of normal-form conversion.

See the [control measurements](../bench/history/2026_12_18_own_clause_siblings/README.md).
