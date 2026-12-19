# Local domains in speculative path macros

The [trial and path checks](../../../decisions/2732_speculative_path_goals.md) passed 139 metaprogram cases and
the reflection differential suite. Agda 2.8.0 and the release agree
on a direct path in a module with and without an extra argument,
including rejection when the endpoints differ. The rollback
specification passed safe double checking and all four release modes.
Meta.Regularity advances to line 225 and remains outside the ledger.

[Alternating one-job reference checks](controls.tsv) agreed on all
61 definitions in Logic.Omniscience. At b9aebe936 the mean user CPU
time was 3.7825 seconds with peak RSS 172,523,520 bytes. With this
change the mean rose by 0.0675 seconds to 3.85 seconds and peak RSS
rose by 917,504 bytes to 173,441,024 bytes. Other checks ran concurrently.
