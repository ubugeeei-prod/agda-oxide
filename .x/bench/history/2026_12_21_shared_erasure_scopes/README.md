# Reuse completed erasure checks under matching local binders

Release A (07fdafd4b) and B (the [change](../../../decisions/3413_shared_erasure_scopes.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5125 and 1.4775 seconds
of user CPU. Maximum resident sizes were 204619776 and 204390400
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.9875
and 1.9700 seconds with peak resident sizes of 275152896 and 280723456 bytes.

Function-universe used 2.0% more peak resident memory and 1.2%
more instructions on average. Substitution's instruction count
was within 0.01% of the baseline. The controls establish identical
results. Concurrent load makes small timing differences inconclusive.

On Equality's Bag-equivalence the reference checker with the earlier
policy exhausted the module budget. B completed 1,009 definitions
in 36.53 seconds of user CPU at a peak of 1,244,839,936 bytes.
The run used the same settings as Function-universe.

For comparison, [earlier probing](early.tsv) at 16,384 visits
with short openings from 1,024 raised Function-universe's peak
from 273,678,336 to 285,261,824 bytes. [Later probing](late.tsv)
and opening retention at 262,144 held the peak within 0.3% on
that control but exhausted the budget on Bag-equivalence.
