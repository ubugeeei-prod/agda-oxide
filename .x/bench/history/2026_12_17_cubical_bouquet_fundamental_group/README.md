# Cubical bouquet fundamental group proof

The [additional roots](additions.txt) raise the cumulative lower bound from
[1029](../2026_12_17_cubical_sphere_bouquet_map/checked.txt) to [1030 of 1,257](checked.txt)
(81.94%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release 8ed2050e4 checked all 76 definitions in
`Cubical.HITs.Bouquet.FundamentalGroupProof` in reference, cached,
native and projection modes. This includes the path constructor
application at line 172. The umbrella import is a separate root
and is not part of this increment.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
