# Keep predicate arguments in applied module members

The [new file](additions.txt) raises upstream Cubical at
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,045](../2026_12_20_cubical_product_walls/checked.txt) to
[1,046 of 1,257](checked.txt) (83.21%). Earlier evidence and the
pinned inventory are unchanged.

[Variable substitution](../../../decisions/2870_explicit_member_predicates.md) lets all
[four release modes](integration.tsv) check 224 definitions of
ZariskiLattice.Base. The release executable used pinned OxCaml,
one job, compact diagnostics and the default 100 million steps per
module. Agda 2.8.0 accepted the [identical source](sources.sha256)
in a separate export with `--no-default-libraries -i .`.
Reference mode on 9f76845f0 stopped at 159:38.

Agda with double checking and all four modes accept the variable
and constructed predicate examples and reject the different receiver
and the ambiguous direct projection. The local lint checks and 806
named cases passed.

[Alternating reference checks](controls.tsv) covered all 34
definitions of Cubical/HITs/KleinBottle/Properties.agda. Mean user
time was 3.2375 seconds on 9f76845f0 (A) and 3.2250 with this change
(B). Peak RSS increased from 314720256 to 315293696 bytes. Other
checks ran concurrently.
