# Projections from indexed results

[Resolving blocked projections](../../../decisions/1046_indexed_projection.md)
adds HITs.Truncation.FromNegTwo.Properties (114 definitions) and its
public import HITs.Truncation.FromNegTwo to the
[previous 494](../2026_12_13_nullification/README.md).
On Cubical f92da774 use `agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`
on both files together. All four modes gave identical output.
Agda 2.8.0 checked the [496 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked237 and SHA-256
`cc7e742caa5a4b9de769a9938ea0de38bff26c371c512e8f86addacaf22aeabd`.

The four modes agreed with Agda 2.8.0 using double checking on
seven successes and seven failures. These include overloaded
projections, shifted indices and missing instances. With two
competing instances, Agda reported ambiguity and agx failed to
find the field on the unresolved type.

## Equal-output control

Repeat the [paired control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against bba01ca2. Both builds returned identical output for
HITs.FiniteMultiset.Properties and HITs.S2.Base. Across
[eight pairs](pairs.csv) the medians were 860 ms wall, 820 ms user
and 129,998,848 bytes peak RSS for both builds. Median retired
instructions moved from 7,430,482,012 to 7,430,305,624.
