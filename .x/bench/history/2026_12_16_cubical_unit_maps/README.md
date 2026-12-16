# Checking maps into the unit ring and Horner evaluation laws

The [additional roots](additions.txt) raise the cumulative lower bound from
[894](../2026_12_16_cubical_horner_forms/checked.txt) to [896 of 1,257](checked.txt)
(71.28%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The solver's evaluation homomorphism used `15ee6a045` with the
record prefix fix from `882e4f76f`. The unit ring used `ef33c15f8`
with the projected path carrier fix in `862915be3` (decision 2314).
All four modes checked the original pointwise uniqueness proof in
`Cubical/Algebra/CommRing/Instances/Unit.agda` at line 37.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
