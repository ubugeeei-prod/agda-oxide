# Compose a section over a higher inductive box

The [dependent case](../../../decisions/2855_dependent_section.md) checks the eight definitions in a
circle section with a natural number fibre and rejects the changed
endpoint in Agda 2.8.0 and all four release modes. The old build
failed the positive case. At f92da774dd687f717fd0db4e095768e1b73c7a8f
KleinBottle.Properties advances from line 205 to 208 in reference
mode. No new entry.

[Alternating controls](controls.tsv) checked the same 86 definitions
in Cubical/HITs/S1/Base.agda with pinned OxCaml in release reference
mode, one job and compact diagnostics. Mean user time fell from
2.385 seconds on 54b2551c7 to 2.330 seconds on B. Peak RSS rose
from 306806784 to 307986432 bytes. Concurrent builds add noise.
