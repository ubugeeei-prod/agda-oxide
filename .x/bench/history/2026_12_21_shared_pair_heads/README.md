# Share a projected head across refined pairs

NegativeContext in Graded Type Theory failed to infer weakening
at 72:5. The earlier parameter supplied its definition context,
then a second refined pair supplied the same projection again.
The release build based on `c2ddd9a77` now checks 849 definitions
in reference mode in 30.71 s user with 2,460,745,728 bytes peak RSS.
Agda 2.8.0 checked the pinned root in 23.32 s elapsed.

[Twenty cases](examples.tsv) agree with Agda 2.8.0 with double
checking in each evaluator. Eight previously rejected proofs pass.
The nine negative controls include conflicting fields, a missing
proof, an invalid absurd pattern and a later unrelated mismatch.
Lint and 1,913 native cases passed, including tests of the binder,
source, field identity and retained arguments of earlier metas.

[ABBA runs](controls.tsv) compare the base (`ge181b`) with the
change (`ng183n`) over 700 weakenings. Explicit arguments check
717 definitions or fail on the same final inequality at 1427:9.
Both cases took 0.07 s user per run. Peak RSS increased from
33,849,344 to 33,865,728 bytes for success and from 33,882,112
to 33,914,880 bytes for rejection. An earlier timing run lost
one result line to output ordering. The table repeats the whole
series with both streams redirected together. With implicit
arguments the base stopped at 27:30 and the candidate finished
717 definitions.
