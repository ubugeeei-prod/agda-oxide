# Keep expensive erasure visits across runs of leaves

Release A (097b32a33 plus the second pattern change) and B (the [change](../../../decisions/3328_costly_erasure_visits.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2150 and 1.2625 seconds
of user CPU. Maximum resident sizes were 202702848 and 203161600
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.0250
and 2.1250 seconds with peak resident sizes of 272187392 and 274268160 bytes.

Initial user CPU rose on both small controls. The alternating
[Substitution repeat](substitution_repeat.tsv) averaged 1.5225 and
1.5025 seconds with peaks of 202784768 and 202833920 bytes.
[Function-universe](function_universe_repeat.tsv) averaged 2.8325
and 2.8525 seconds with peaks of 274104320 and 272891904 bytes.
The repeat outputs matched. Instructions changed by less than 0.1%
on both series under varying concurrent work.

On the [22-layer alternating graph](../2026_12_21_long_erasure_walks/README.md),
the [eight runs](grow.tsv) all checked eight definitions. Mean CPU rose
from 0.1500 to 0.1525 seconds. Peak resident size went from 25083904 to
25067520 bytes. An exploratory six-way branching graph at depth eleven
exhausted the checking budget on A. It is outside these timings.

The comparison uses the tree of 097b32a33 with the
[second pattern change](../../../decisions/3327_second_record_pattern.md)
on both sides, before integrating the concurrent pair changes.

On [Modality.Basics](basics.tsv) all four reference runs checked
the same 3279 definitions. Mean instructions fell from 264.98 to
234.13 billion and peak resident size from 1366671360 to 1309343744
bytes. Mean CPU fell from 21.99 to 16.88 seconds. The first A run
coincided with a build, so timing alone overstates the improvement.
On Modality.Identity, A ran out of steps at Basics line 5183 and B
checked 810 definitions in all four modes using default limits.
