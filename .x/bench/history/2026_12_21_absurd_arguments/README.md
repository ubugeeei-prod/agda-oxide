# Check singleton reflected absurd clauses in argument order

Replaying all 103 agda2hs files revealed an extra definition for
Haskell.Data.Maybe (10 instead of 9). Both builds accepted every
file. The restored digest of the ordered reference check lines is
`ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`,
matching the [earlier replay](../2026_12_21_complete_replay/verified.tsv).
With the pending function clause change, two jobs took 2.90 s and
122,601,472 bytes peak RSS. The combined build also passed lint and
1,486 named cases. [DecEqFast](integration.tsv) still checks 1,326
definitions in each mode with one job and default budgets.

[Alternating reference runs](controls.tsv) compare f9a00febd to
the same build with this change before qualifying the local clause
type. All eight ReduceDec runs checked 35 definitions. Mean user
time rose from 5.3975 to 5.4225 s. Maximum RSS fell from 352,026,624
to 351,109,120 bytes. The timings are controls only.
