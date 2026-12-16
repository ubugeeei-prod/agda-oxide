# Checking finitely generated ideals of commutative algebras

The [additional roots](additions.txt) raise the cumulative lower bound from
[958](../2026_12_17_cubical_ideal_images/checked.txt) to [959 of 1,257](checked.txt)
(76.29%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

At 53a9e13eb each of the four evaluator modes checked the same 41
definitions. The module imports the surjective image of a ring ideal
and finitely generated ring ideals. This run checks their use in
commutative algebras with no edits to the upstream module.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
