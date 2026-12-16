# Checking Horner forms and commutative algebra notation

The [additional roots](additions.txt) raise the cumulative lower bound from
[889](../2026_12_16_cubical_algebra_actions/checked.txt) to [894 of 1,257](checked.txt)
(71.12%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The module view used the checker in `021553823`. Notation used the
same implementation with the record prefix fix from `882e4f76f`.
The three solver modules used the latter fix on `15ee6a045`, including
the editor goal display update. No solver shortcut was enabled.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
