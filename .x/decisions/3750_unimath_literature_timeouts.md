# Resolve both agda-unimath literature timeouts

The [original audit](../bench/history/2026_12_22_agda_acceptance/files.tsv)
ran out of time on two roots in this project. Both passed in a
longer session with warm imports. At the [ring-theory snapshot](../bench/history/2026_12_23_unimath_ring_theory_index/README.md)
all 42 outstanding agda-unimath roots now have upstream acceptance
evidence. Keep the checked count at 3,029 of 3,071 until the Ag2O
runs pass. Neither timeout was excluded from the target.

The source tree and library file matched the pin
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`. Use the same
[export as the group replay](3741_unimath_grothendieck_groups.md).
Preserve the interfaces of dependencies, including those from
checking the ring-theory, metric-spaces and group-theory indexes.
Remove only the root interface before each run in table order.
From the export, run Agda 2.8.0-3d04bac with the project library.

```sh
rtk proxy /usr/bin/nice -n 15 /usr/bin/time -lp agda \
  --no-default-libraries "$file" +RTS -M4G -RTS
```

| File | Exit | Wall s | User s | Maximum RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| `src/literature/wikipedia-list-of-theorems.lagda.md` | 0 | 139.96 | 64.36 | 2254110720 |
| `src/literature.lagda.md` | 0 | 33.66 | 29.42 | 2308440064 |

These measurements describe the two warm runs. The cost of rebuilding
the import graph from scratch remains open.
