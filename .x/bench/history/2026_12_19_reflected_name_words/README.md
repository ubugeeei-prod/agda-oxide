# Compare repeated word projections of quoted names

The [name word comparison](../../../decisions/2808_reflected_name_words.md) checked
both components in four fresh one-job release processes. Each mode
reported four definitions in the probe. This adds no package file.

The [ABBA ABBA control](controls.tsv) checked Cubical Mini's
Order.Constructions.Bool with one reference job per fresh release
process. All eight checks reported 59 definitions. Mean user CPU
was 12.32 s before (6b946859e) and 12.28 s after. Peak RSS was
441,892,864 and 441,286,656 bytes during concurrent package work.
