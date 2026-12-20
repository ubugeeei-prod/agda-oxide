# Restrict numeral walls before reading their values

The [restricted reading](../../../decisions/2864_literal_capture.md) restores all 68 definitions
of Cubical/Data/Fin/LehmerCode.agda at
f92da774dd687f717fd0db4e095768e1b73c7a8f, already in the ledger.
Reference, cached, native and projection took 16.95, 16.99, 17.78
and 18.60 user seconds respectively at the default 100 million
steps per module. The earlier partial-universe build exhausted
that budget in reference mode. The build before it needed only
7.65 user seconds. The recovered check remains more expensive.

[Alternating controls](controls.tsv) checked 34 definitions of
Cubical/HITs/KleinBottle/Properties.agda using pinned OxCaml,
release, reference mode, compact diagnostics and one job. Mean
user time rose from 2.6475 seconds on 9cd34c4c8 to 2.7225 on B.
Peak RSS fell from 315506688 to 315260928 bytes. Concurrent
checks affected the early runs.
