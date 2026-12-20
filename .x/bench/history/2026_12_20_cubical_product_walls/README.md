# Compose inductive products across opposite faces

The [new file](additions.txt) raises upstream Cubical at
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,044](../2026_12_20_cubical_klein_exports/checked.txt) to
[1,045 of 1,257](checked.txt) (83.13%). Previous evidence and
the pinned ledger are unchanged.

The [product rule](../../../decisions/2858_product_walls.md) checks all 55 definitions of EPA2020 in
[four fresh release processes](integration.tsv) with pinned OxCaml,
compact diagnostics, one job and the default 100 million steps per
module. Agda 2.8.0 accepted the [same file](sources.sha256) with
`--no-default-libraries -i .`. All modes agree with Agda on the
numeral pair, the projected loop and rejection of the swapped walls.
The previous executable stopped at line 261 in all four modes.

[Alternating controls](controls.tsv) checked 34 definitions of
Cubical/HITs/KleinBottle/Properties.agda in reference mode.
Mean user time fell from 2.3925 seconds on cda5208cc to 2.3800 on
B. Peak RSS fell from 318046208 to 316227584 bytes. Other checks
ran concurrently.
