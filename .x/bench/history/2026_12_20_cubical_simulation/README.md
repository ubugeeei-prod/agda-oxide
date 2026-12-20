# Check well-order simulations on upstream Cubical

The [replay](../../../decisions/2888_cubical_simulation.md) adds
[one source](additions.txt) to the [previous 1,053](../2026_12_20_cubical_algebra_univalence/checked.txt)
on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f. The
[upstream total](checked.txt) is 1,054 of 1,257 (83.85%).
The pinned inventory is unchanged.

The release executable at fcfb599e0 checked all 288 definitions of
Woset.Simulation with one job, compact diagnostics, `--include .` and
default resource limits. [Four fresh processes](integration.tsv)
ran concurrently. Agda 2.8.0 checked [the same source](sources.sha256)
in a separate export. All four modes stopped on Data.Ordinal.Properties
at 73:12 with a projected metavariable as the scrutinee type.
