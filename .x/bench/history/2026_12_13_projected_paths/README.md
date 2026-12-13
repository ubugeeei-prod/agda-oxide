# Projected paths and interval aliases

The [15 targets](targets.tsv) cover five M-type roots, three queue
roots, two James roots and five imports of Data.Fin.Properties
including itself. The [boundary changes](../../../decisions/1027_projected_paths.md)
admit the first ten. The other five now reach line 856 in the Fin
file, a qualified projection in a mixed definition.

All [413 roots](checked.txt) passed together with three workers,
including the [previous 403](../2026_12_13_queue_coalg/README.md).
Agda 2.8.0 checked the same upstream f92da774 set using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked139 and SHA-256
`34642f96a350dab57fc9b9492b095de311c2fc269f5e8dcdb0a8e985d6337e19`.
Reference, cached, native and projection modes printed identical output
for the ten new roots with two workers. The 171 pinned Cubical and
103 agda2hs successes also agreed across modes with three workers.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on HITs.FiniteMultiset.Properties and HITs.AssocList.Base.
Both builds printed 52 and 10 definitions with identical stdout.
Against 0449aa66 across [eight pairs](pairs.csv), median wall time
changed from 1,095 to 1,055 ms, user time from 990 to 970 ms and peak
RSS from 123,068,416 to 123,142,144 bytes. Other checks ran concurrently.
