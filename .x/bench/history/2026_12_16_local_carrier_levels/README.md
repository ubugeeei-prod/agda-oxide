# Local carrier universe inference

Compare `5be1a331` with the [local carrier change](../../../decisions/2139_local_carrier_levels.md)
alone. Build `agda-oxide/bin/ag2o.exe` with four Dune jobs on macOS
arm64, Apple M2 Max, OxCaml 5.4.0+ox. Measure fresh processes with
`/usr/bin/time -lp`. The candidate build preceded a comment and
test update. The checker binaries had these SHA-256 digests.

| Build | SHA-256 |
| --- | --- |
| Baseline | `709fc5771488e0ffbe2a4470be982feea02410dd6ef504dc9b1697e98d3577bd` |
| Candidate | `abc6a12928f7a2e0af70bcd75ec80a34f61cc1aacbad9d92eabcc0a47065a14e` |

## Original package sources

Use [agda-unimath at 6ccc9c784201](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817).
Run Agda 2.8.0 from a separate copy with the package settings and
compare the source bytes. Set `SRC` to the original source directory.
Use the default checking budgets for Ag2O.

```
agda --no-default-libraries src/FILE +RTS -M4200M -RTS
ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include SRC SRC/FILE
```

The reference baseline exhausted the default step budget on
`truncation-equivalences` after 17.67 wall seconds and 13.73 user
seconds, with 657768448 bytes peak RSS. It also exhausted
`--max-steps 240000000` after 23.19 wall seconds and 21.85 user
seconds, with 965083136 bytes peak RSS. Comparing either failure
with a complete check would misstate the performance change.

Agda accepted each file below. Each row gives the candidate in
reference, cached, native and projection order. All four modes
returned byte-identical standard output per file. The machine
also ran other builds, so the timings cannot rank evaluators.

| File | Definitions | Wall seconds | User seconds | Peak resident bytes |
| --- | ---: | --- | --- | --- |
| `foundation/truncation-equivalences.lagda.md` | 67 | 5.88 5.58 5.57 6.00 | 5.18 5.43 5.36 5.82 | 646512640 647659520 649379840 647053312 |
| `foundation/epimorphisms-with-respect-to-truncated-types.lagda.md` | 19 | 18.26 12.55 12.50 12.61 | 15.07 12.40 12.32 12.41 | 1110261760 1109983232 1109999616 1110458368 |
| `set-theory/cardinality-projective-sets.lagda.md` | 33 | 20.61 19.59 19.55 19.81 | 20.01 19.21 19.20 19.44 | 2174058496 2184036352 2174173184 2174746624 |
| `foundation/dependent-epimorphisms-with-respect-to-truncated-types.lagda.md` | 2 | 13.08 13.36 14.43 14.45 | 12.75 13.06 13.44 13.84 | 1099350016 1100005376 1101627392 1111851008 |
| `synthetic-homotopy-theory/truncated-acyclic-maps.lagda.md` | 30 | 17.80 14.96 14.74 14.78 | 16.97 14.67 14.49 14.54 | 1445724160 1442889728 1445281792 1426964480 |
| `set-theory/dependent-products-cardinals.lagda.md` | 10 | 19.62 19.62 19.99 20.07 | 19.31 19.33 19.53 19.77 | 1997799424 2004008960 2011348992 1994129408 |
| `synthetic-homotopy-theory/0-acyclic-maps.lagda.md` | 5 | 14.95 15.66 23.52 16.16 | 14.65 14.99 18.13 15.68 | 1288404992 1288142848 1290846208 1437614080 |
| `synthetic-homotopy-theory/0-acyclic-types.lagda.md` | 5 | 14.53 14.65 16.08 19.32 | 14.31 14.38 15.29 17.57 | 1304657920 1302003712 1303347200 1401716736 |

Agda also accepted `synthetic-homotopy-theory/1-acyclic-types.lagda.md`.
The external monitor stopped Ag2O when RSS exceeded 4650000 KiB.
The reference trial reached 4798169088 bytes. Exclude this incomplete
check from coverage. Its typing result remains unknown.

## Regression controls

The session, metas, head elimination, head application, heads, indices
and unification executables passed 543 named cases including
differentials. On five small sources all four modes agreed with
Agda 2.8.0 `--double-check --ignore-interfaces --no-libraries`.
The local carrier with either ordering of the join and a constructed
pair passed. A wrong equality to a single component and two
reciprocal bounds with no carrier evidence failed. The baseline
left an unsolved argument in both local carrier examples.

## Equal-output comparisons

Run the same reference check on previously successful inputs in
baseline, candidate, candidate, baseline order. Standard output
matched byte for byte on all runs.

| Input under `foundation/` | Wall seconds | User seconds | Peak resident bytes | Retired instructions |
| --- | --- | --- | --- | --- |
| `equality-fibers-of-maps.lagda.md` | 0.29 0.28 0.28 0.29 | 0.27 0.27 0.27 0.27 | 55951360 56311808 56475648 56147968 | 2609755075 2583396561 2583352322 2599284676 |
| `truncations.lagda.md` | 3.97 3.89 3.90 3.90 | 3.87 3.82 3.83 3.84 | 535986176 533512192 533659648 535986176 | 40074677465 39528019713 39528136352 40062933197 |

Mean instructions fell by 0.81% and 1.35% respectively. Mean
peak RSS increased by 344064 bytes on the first input and fell
by 2400256 bytes on the second.
