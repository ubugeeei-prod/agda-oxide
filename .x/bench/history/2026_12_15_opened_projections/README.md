# Direct field calls after recognizing opened projections

Compare the development checker at 55fa3e4a1 (pre) with the
[opened projection change](../../../decisions/1911_opened_projections.md)
(tc3), using the pinned OxCaml compiler on a shared Apple Silicon host.
Use the Tree and Branch declarations in the termination shape regression.
Repeat this mutual group with distinct numeric suffixes on go and visit
125 times ([small](small.csv)) and 1,000 times ([large](large.csv)).

```agda
mutual
  go : Tree → Nat
  go leaf = zero
  go (node b) = visit b
  visit : Branch → Nat
  visit b = go (Branch.next b zero)
```

Each input passed Agda 2.8.0 with --safe --without-K --double-check.
Alternate process order in eight pairs under /usr/bin/time -lp, running
ag2o check --jobs 1 --diagnostics compact Batch.agda. Each pair gave
identical stdout (256 and 2,006 definitions). Direct field calls keep
the accepted work equal. The old binary rejects the local open variant.

On the small input mean wall time rose from 30 to 167.5 ms, including a
1.15 s first run after the build. On the larger input user CPU was
40 ms throughout at timer resolution, mean wall time rose from 50 to
60 ms (two slower runs), mean instructions fell 0.09% and mean peak RSS
fell 0.14%. These observations do not establish a speedup.
