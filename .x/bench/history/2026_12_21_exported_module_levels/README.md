# Reify solved levels in exported member signatures

The release executable at `5f886be0e` disagreed with one of 30
accepted module system HIR snapshots. The same difference reproduced
with only the named argument optimization on `ed75c93a2`.
In ex27_moduleapplication, SortNat.insert and SortNat.sort retained
applications of solved metas instead of the level lzero. With this
guard on `fe2e4cae7`, all 30 existing HIR snapshots match byte for
byte. Lint and 1,011 named cases passed. The modules test still checks the local example with 6,500
steps. The two TypeTopology roots in the [game search run](../2026_12_21_topology_game_search/README.md)
still check 511 and six definitions respectively in all four modes.

The [local application controls](controls.tsv) compare the release
build at `5f886be0e` (mix206n) and the guarded build (ag211n)
in ABBA order. Both check 12 definitions at two tree heights with
default limits and compact diagnostics. Every elapsed time was 0.02 s.
User time was at most 0.01 s. Peak RSS rose from 17,268,736 to
17,301,504 bytes on the smaller tree and from 17,235,968 to
17,334,272 bytes on the larger one.
