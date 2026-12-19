# Share arguments of blocked calls in a full-context solution

[Full-context readback](../../../decisions/2772_blocked_call_solutions.md)
lets Structures.FinSet reach the last instance search at 169:7 in
6.87 seconds and 414,777,344 bytes peak RSS. An earlier reference
run with the initial alias implementation was stopped during the
nested instance search after 98.64 seconds at 31,680,430,080 bytes.
Neither run qualifies as a package success.

[ABBA ABBA](controls.tsv) compares 8f1622d4d (A) with the change (B).
All eight fresh reference release checks of Structures.FinOrd
used one job and default limits and checked 55 definitions each.
Mean user time fell from 8.31 to 7.68 seconds and maximum peak RSS
from 547,520,512 to 484,278,272 bytes. Some runs overlapped builds
and tests. The evaluation and unification suites passed 202 and
359 named cases respectively. Eleven elaboration suites passed.
