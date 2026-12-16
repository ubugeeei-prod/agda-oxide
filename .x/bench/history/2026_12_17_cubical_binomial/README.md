# Checking the Cubical binomial theorem

The [additional roots](additions.txt) raise the cumulative lower bound from
[948](../2026_12_17_cubical_polynomials_pointwise/checked.txt) to [949 of 1,257](checked.txt)
(75.50%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The [retained fold change](../../../decisions/2332_retained_fold_wrappers.md) on
584c7528b checks all 69 definitions in the binomial theorem. Before the
change, implicit inference failed at line 75.

[Control runs](controls.tsv) alternate the original release build
(dec17a) and the change (fold2) on Algebra/Group/GroupPath,
Algebra/CommRing/Properties and Algebra/CommRing/Ideal/Base. The command below used reference mode and
the complete output matched for each root. Average retired instructions
changed by −0.09%, −0.02% and −0.02%, peak RSS by less than 0.01% each. User CPU
changed by −7.21%, −8.08% and −2.46% with concurrent tests and compilation on the
same host. These samples do not establish a speedup.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
