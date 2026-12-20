# Preserve open families during structure comparisons

The [change](../../../decisions/2892_open_families.md) restores the Ordinal import chain without losing
the permutation or algebra checks. All [four inputs](integration.tsv)
were already counted at Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`.
The ledger is unchanged. Each run used a fresh release process,
one job, default budgets and one input. The parent exhausted the
budget in Simulation at 693:32 when checking Ordinal.

The [control](controls.tsv) checked KleinBottle.Properties (34 definitions)
in reference mode using two ABBA blocks, A at `7bf4de1f8` and B with
the change. Mean user time increased from 3.068 to 3.153 seconds.
Maximum RSS rose from 321,191,936 to 321,388,544 bytes. Other checks
were running concurrently. The change is for compatibility.
