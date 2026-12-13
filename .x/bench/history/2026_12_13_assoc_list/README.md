# Association lists and free commutative monoids

Check the [five roots](targets.tsv) that failed at AssocList.Properties
line 197 after [finite multisets](../2026_12_13_finite_multiset/README.md).
All five pass with [square parameter recovery](../../../decisions/1023_square_parameters.md)
and [shared evaluation](../../../decisions/1021_common_evaluation.md).
Testing the two elaborator changes on b919999f without shared evaluation
admitted both AssocList roots but exhausted the resource budget on
the other three.

The [394 upstream paths](checked.txt) include the previous 389.
All passed in one agx run with three workers. Reference, cached, native
and projection evaluation produced identical output on the five additions
in sorted order with two workers (1, 0, 36, 0 and 13 definitions).
Agda 2.8.0 checked the same 394 paths at upstream f92da774 using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked120 and SHA-256
`ea1a255a7d452899beed018142391505ba15c8cf98a4dac64592b4df6f53e2b7`.

## Equal-output control

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on HITs.FiniteMultiset.Properties and HITs.AssocList.Base. Both builds
reported 52 and 10 definitions with identical output. Compared with
06ba9ef8 across [eight pairs](pairs.csv), median wall time changed
from 835 to 830 ms, user time from 800 to 795 ms and peak RSS from
126,910,464 to 126,918,656 bytes. The differences are small relative
to the spread while other corpus checks ran concurrently.
