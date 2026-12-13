# Eliminate localization paths

Of the eight upstream Cubical `f92da774` roots blocked at
HITs.Localization.Properties line 16, [two pass](targets.tsv)
with the [applied field check](../../../decisions/1017_localization.md).
The remaining six now reach HITs.Nullification.Properties line 38.
Reference, cached, native and projection modes agree on both new
roots. The Properties module checks the recursor. The other module
re-exports the checked definitions.

The [382 paths](checked.txt) include the
[previous 380](../2026_12_13_applied_fields/README.md). A single
three-worker process checked the complete list. Agda 2.8.0 imported
the same modules following the
[importer procedure](../2026_12_13_reflected_set/README.md) with name
Checked105 and SHA-256
`5c7def2254119dc33e0dfe052e1148fae56a56d628779f11795aecb1c4e876fc`.

## Equal-output control

Use the [previous procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on HITs.Nullification.Base and HITs.Localization.Base with reference
evaluation. Every process reported 14 definitions per module with
identical stdout. In [eight pairs](pairs.csv), both 3766e755 and
the candidate took 500 ms wall and 470 ms user at the median.
Median peak RSS went from 87,056,384 to 86,925,312 bytes.
