# Integer quotients

The [two changes](../../../decisions/1031_integer_quotients.md) add five
roots to the [previous 459](../2026_12_13_integer_paths/README.md).
The [individual checks](targets.tsv) used one worker per root on Cubical
f92da774. DeltaInt.Properties printed 10 definitions, QuoInt.Properties
65 and QuoQ.Base 17. The two re-export modules printed zero. The other
three checks reached QuoQ.Properties line 123 or QuotientGroup line 59.
Agda 2.8.0 checked the [464 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked164 and SHA-256
`f6f3a0ae6ca7ef402ea150f2170dbf44a33786549031909f47902e1dde8a6b97`.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
with HITs.FiniteMultiset.Properties and Functions.Morphism. Both builds
printed 52 and 10 definitions with identical output. Against 4682c19d
across [eight pairs](pairs.csv), median wall and user time stayed at
625 and 595 ms. Median peak RSS rose from 95,821,824 to 96,468,992 bytes.
Other checks ran concurrently.
