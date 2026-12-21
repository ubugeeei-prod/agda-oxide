# Split a forced hidden index before the proof argument

At `21b3b590d` Inequality in Graded Type Theory stops at 988:9.
One proof constructor would need to solve an occurrence of the
index inside its own successor. This change checks all 2,078
definitions in 31.53 s user with 2,449,096,704 bytes peak RSS
in the reference evaluator. Ordinary Agda 2.8.0 checked this
source in 47.28 s elapsed.

All four modes agree with Agda 2.8.0 with double checking on
[thirteen examples](examples.tsv). Three newly accepted inputs
have a forced index. Eight negative controls include an invalid
right side, a nonempty absurd pattern and an uncovered third
constructor. A separate probe with only the first clause and
inferred absurd clauses remains unsupported.

[ABBA controls](controls.tsv) compare the same base (a) with
this change (b). Both check 168 definitions or reject at 656:33
with the same type mismatch. User times range from 0.01 to 0.02 s.
Peak RSS on success changed from 26,214,400 to 26,148,864 bytes.
On rejection it rose from 26,165,248 to 26,181,632 bytes.

A second release build passed lint and 1,496 named tests.
The same root checked in 27.92 s user and 2,443,591,680 bytes
peak RSS.
