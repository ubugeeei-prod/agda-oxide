# Size polarity of level-polymorphic fields

Release A (`5543e6d91`) and B (the [field change](../../../decisions/2579_sized_field_levels.md))
checked all 34 standard library files under Codata/Sized with identical
per-file definition counts. The [alternating controls](controls.tsv)
used pinned Equality's Conat.agda with both manifest roots, reference
mode, compact diagnostics, one job and default limits.

All eight fresh processes reported 821 definitions. Mean user CPU
was 2.9500 and 2.9475 seconds respectively. Peak resident size was
355,991,552 and 356,188,160 bytes. Other checks ran concurrently.
