# Keep a completed field comparison within its declaration group

The release at `f7ff8e4bb` (`tt313n`) and the change on top of
`ebb30c7f5` (`tt316n`) check all 1,796 definitions in Groups.Free in
each evaluator. The intervening commit records coverage only.
With one job, reference evaluation, default limits, compact diagnostics
and `OCAMLRUNPARAM=o=25`, retired instructions fell from
234,006,283,097 to 210,823,769,397 (9.91%). User time fell from
25.95 to 23.01 s and peak RSS rose from 442,695,680 to 443,334,656
bytes. These are single runs on a shared host.

The original build exhausted the step budget importing Groups.Free
from deprecated.EGroups.MediatingMap. The new build checked all 146
definitions of the importer in every mode. Reference evaluation took
23.11 s user time at 444,170,240 bytes peak RSS.

The [ABBA controls](controls.tsv) use `o=35` with the previous
[pair examples](../2026_12_21_ordinary_field_retries/README.md).
Both builds reject the bad equality and unsolved argument at the same
locations. The latter took 0.20% more instructions. The positive
pair used 16,384 more bytes at peak. PerfectMaps kept 399 definitions
and took 1.73 and 1.59 s mean user time. Maximum RSS rose from
126,812,160 to 127,631,360 bytes.

The new helper test failed before the change. Release lint, 2,499
named cases and 30 module system HIR comparisons passed.
