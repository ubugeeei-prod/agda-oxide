# Projected lines

With [the inference rule](../../../decisions/1074_projected_lines.md),
the [two sources](added.txt) at Cubical f92da774 passed together
in reference mode with two jobs and compact diagnostics. The output
listed 148 and 70 definitions with empty stderr. Agda 2.8.0 accepted
the same two imports in order in Checked396, SHA-256
`91ba7894fa16da3e4e840983919ab965aa416b4221ca9ed4127033de36a1c588`.
Use the [same importer flags](../2026_12_13_reflected_set/README.md).
The [cumulative list](checked.txt) extends the [previous 556](../2026_12_13_index_transport/README.md).

All four evaluators agreed with Agda 2.8.0 on eight positive and
six negative reduced examples. These include a varying path argument
and replacing either endpoint by a record with identical projections.
The latter two fail as required. Core and elaboration tests and the
owned feature suite passed.

## Equal-output control

Repeat the [alternating reference control](../2026_12_13_level_sums/README.md)
on HITs.FiniteMultiset.Properties and HITs.S2.Base with one job.
All [eight pairs](pairs.csv) after warmup had identical success
lines (52 and 4 definitions). Other checks ran concurrently.

| Apple Silicon macOS, medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| d4f9f8c4 | 1.390 | 1.105 | 130,908,160 | 7,615,271,619 |
| Projected lines | 1.425 | 1.115 | 131,006,464 | 7,619,736,627 |

The wall median rose 2.5% and the instruction median rose 0.06%.
Timing samples overlap. Keep this change for compatibility.
