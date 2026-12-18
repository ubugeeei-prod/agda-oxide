# Pinned project coverage at 49b2304f2

The cumulative count is **6,865 / 12,343 (55.62%)**. Of 52 projects,
14 have a recorded success for every path. The other 38 have 5,478
paths without a recorded success. This combines checks at different
revisions. It does not establish a full replay at this commit.

| Source of the results | Checked | Total |
| --- | ---: | ---: |
| [First five projects](../2026_12_18_pinned_inventory/README.md) | 1,957 | 2,919 |
| [Additional projects](../2026_12_18_unascribed_nbe_complete/README.md) | 4,908 | 9,424 |
| **All projects** | **6,865** | **12,343** |

## Inventory check

For each entry in the [manifest](../../../fixtures/manifest.json),
compare the fixture HEAD to its pinned revision. List tracked paths
with `git ls-tree -r --name-only HEAD` under its coverage roots and
filter by its configured extensions, defaulting to `.agda`.
All 52 revisions matched. Every one of the 4,908 distinct paths in
the [additional ledger](../2026_12_18_unascribed_nbe_complete/current.txt)
was present in the selected inventory. See the [per-project counts
and revisions](projects.tsv).

The additional count rose by 151 since the previous inventory snapshot.
The two counts use the same pinned Cubical v0.9 tree and count Agda
primitive files as direct inputs. The [remaining paths](remaining.txt)
in mech_type_theories are 14 Mint files and the top-level import.
