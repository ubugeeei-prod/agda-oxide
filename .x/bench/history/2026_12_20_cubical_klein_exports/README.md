# Check the Klein bottle public module

The [public module](additions.txt) raises cumulative upstream Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,043](../2026_12_20_cubical_klein_winding/checked.txt)
to [1,044 of 1,257](checked.txt) (83.05%). The pinned ledger and
all previous evidence are unchanged.

[Four fresh checks](integration.tsv) on the release build for
d105e6230 passed at the default step budget with one job and compact
diagnostics. The [module](sources.sha256) imports both dependencies
publicly and introduces zero [local definitions](../../../decisions/2857_klein_exports.md).
Agda 2.8.0 accepted the same source with `--no-default-libraries -i .`.
