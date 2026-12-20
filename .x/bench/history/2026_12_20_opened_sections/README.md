# Check both sections of opened binary methods before path endpoints

With the [section rule](../../../decisions/2876_opened_sections.md), the first 337 lines of
Cubical/AlgebraicGeometry/ZariskiLattice/UniversalProperty.agda at
f92da774 check in reference mode (612 definitions, 32.59 seconds of
user time, peak RSS 1665024000 bytes). This diagnostic copy changes
the module name to LatticePrefix. Agda 2.8.0 accepts it. On eee33ba1a
it stops at 299:15 (32.38 seconds, 1712734208 bytes). The full file
still exhausts the default budget and is excluded from coverage.

All four modes and Agda 2.8.0 with double checking accept the shorter
two-section example and reject reversing the meet operands on either
side. These smaller checks guard endpoint comparison. The prefix
above reproduces the inference failure. Lint and 1,291 named cases
passed.

[Alternating checks](controls.tsv) used pinned OxCaml release
builds, reference mode, one job and compact diagnostics. All eight
checked the same 34 definitions of Cubical/HITs/KleinBottle/Properties.agda.
Mean user time increased from 3.31 seconds on eee33ba1a (A) to 3.33
seconds (B). Peak RSS went from 316817408 to 316276736 bytes. Other
checks ran concurrently.
