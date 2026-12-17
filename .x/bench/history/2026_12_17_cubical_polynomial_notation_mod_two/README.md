# Checking Cubical multivariate exports and notation

The [additional roots](additions.txt) raise the cumulative lower bound from
[967](../2026_12_17_cubical_polynomial_entries/checked.txt) to [969 of 1,257](checked.txt)
(77.09%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The release build from 0b40338e6 checked the public re-export in
Multivariate.Base (zero local definitions) and all 12 definitions of
MultivariatePoly-notationZ2 in four modes. Host suspension overlapped
the 724.48 second projection sample. These results establish acceptance
only. The separate EquivCarac roots still exhaust the checking budget.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
