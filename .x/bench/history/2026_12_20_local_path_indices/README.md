# Keep indices in local path signatures

A pair field indexed by a branching tree tests the [two uses of
signature quotation](../../../decisions/2871_local_path_indices.md). On the pinned OxCaml release build, the
least passing reference budget found by binary search for SplitOk
was 78,331 steps on c58efb313, 23,785 after changing the scheduling
test alone and 540 after both changes. The source is the regression
in definition_body_test.ml with its module renamed and the endpoint
set to zero. Agda 2.8.0 with double checking and all four evaluators
accept it and reject suc zero at i0. The four modes also report a
resource error at 100 steps. Lint and 872 named cases passed.

[Alternating runs](controls.tsv) checked all 34 definitions of
Cubical/HITs/KleinBottle/Properties.agda in reference mode with
one job and compact diagnostics. Mean user time increased from
3.2200 seconds on c58efb313 (A) to 3.2675 (B). Peak RSS rose from
316112896 to 316489728 bytes. Other checks ran concurrently.

A separate instrumented run on upstream Cubical f92da774 reached
uniqHelper with 86,284,659 steps remaining. The uninstrumented
UniversalProperty check still exhausted its 100 million steps.
The coverage ledger is unchanged.
