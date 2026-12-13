# Reflection on upstream Cubical

Use the [same upstream source](../2026_12_13_unary_transport/README.md)
at `f92da774dd687f717fd0db4e095768e1b73c7a8f`. Of the 48 sources
stopping on the missing name in Tactics.Reflection or Structures.Auto,
[11 now pass](added.txt), 35 are rejected later and two reach the
resource limit. The [individual statuses](targets.tsv) use 0, 1 and 3
respectively. Check each in a fresh process with a 35-second limit.

Combine the [362 previous paths](../2026_12_13_unary_transport/checked.txt)
and 11 additions, sorted by path. All 373 passed together with
`agx check --jobs 4 --include ROOT` followed by the paths under ROOT.
All four evaluators produced identical output on the 11 additions
with two workers. This is a lower bound on 1,257 sources. It does
not change the pinned v0.9 counts.

Agda 2.8.0 accepted an importer with the header `module Checked98 where`
and one `import` per path in the same order. Remove the extension and
replace slashes with dots. The importer SHA-256 was
`a2ec1577185114aa2fd7b211bf39a605907bcbe3035d5e7b033d08edc373f59b`.
Use `agda --no-libraries --safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness -i . Checked98.agda`
in the package root. This compares source acceptance.

## Control

Compare `8d77bf26` with [the reflected Set change](../../../decisions/1011_reflected_set.md)
on Structures.Macro and Reflection.Base, following the
[earlier protocol](../2026_12_13_unary_transport/README.md#equal-output-control).
Both reported 26 and nine definitions with identical stdout.
Across [eight pairs](pairs.csv), median wall time was 590 ms on both
builds. Median user time went from 660 to 650 ms and peak RSS from
95,444,992 to 96,337,920 bytes. The differences are within the sample
spread.
