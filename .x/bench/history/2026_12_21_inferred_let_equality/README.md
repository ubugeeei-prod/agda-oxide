# Retain the endpoints of a local equality

In the [ABBA runs](controls.tsv), `mq252base` is `a95049912`
and `mq252a` includes this change before formatting. The
reference evaluator used one job, compact diagnostics,
default limits and `OCAMLRUNPARAM=o=35`. Eighty inferred
local proofs checked 167 definitions with mean elapsed time
of 0.03 to 0.01 s. Retired instructions went from 312.0 to
153.5 million and peak RSS from 26,902,528 to 21,331,968
bytes. The same controls followed by a false equality failed
at 177:7 in both builds. Mean elapsed time went from 0.03
to 0.01 s, instructions from 313.6 to 153.8 million and
peak RSS from 26,968,064 to 21,430,272 bytes. User times
rounded to zero on the short candidate runs.

PerfectMaps checked 399 definitions in both builds with mean
user time of 1.425 to 1.420 s and peak RSS of 126,763,008
to 127,287,296 bytes. In a separate reference check at
`OCAMLRUNPARAM=o=60`, the universal property of short maps
from metric quotients exhausted the checking budget on the
baseline. The candidate checked all 29 definitions in 32.21 s
user time with peak RSS of 1,368,162,304 bytes.

The new test failed at 5,000 steps on `970e1d7e7` and passed
with the change in all four modes. It still rejects distinct
indices and reports exhaustion at 100 steps.
The first integration passed lint and 1,523 native cases.
After incorporating `d0ae150be`, lint and 564 focused cases
passed including both sets of additions. The final integration at
`a85ae87af` passed lint and 314 cases covering definitions,
applications, expressions and binders.
