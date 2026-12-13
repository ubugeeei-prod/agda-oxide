# Nested eta fields

[Section inference](../../../decisions/1032_nested_eta_fields.md)
adds Cubical.Algebra.Group.QuotientGroup (100 definitions) to the
[previous 464](../2026_12_13_integer_quotients/README.md).
The other four [individual checks](targets.tsv) still reject
`--lossy-unification` in GroupPath or ZAction. Agda 2.8.0 checked
the [465 roots](checked.txt) at f92da774 using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked165 and SHA-256
`63d1eea9391af22ccbe0ae6b665563d3735869168dab1bd7111ad05d452475ff`.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
with HITs.FiniteMultiset.Properties and Functions.Morphism. Both builds
printed 52 and 10 definitions with identical output. Against b604a31e
across [eight pairs](pairs.csv), median wall time moved from 615 to
610 ms and median user time stayed at 590 ms. Median peak RSS moved
from 96,493,568 to 96,337,920 bytes. Other checks ran concurrently.
