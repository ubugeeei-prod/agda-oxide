# Ordered ring imports and fast integers

The [additional roots](additions.txt) raise the cumulative lower bound from
[984](../2026_12_17_cubical_congruence/checked.txt) to [986 of 1,257](checked.txt)
(78.44%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Follow-up to [decision 2370](../../../decisions/2370_path_macro_images.md).
The same ord18y executable checked the umbrella module (zero local
definitions, two public imports) and the fast integer instance (189
definitions) in separate processes. The ordinary integer instance
was already counted in the preceding entry.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
