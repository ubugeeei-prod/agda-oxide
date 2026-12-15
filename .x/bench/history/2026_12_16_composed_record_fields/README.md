# Cubical record-valued compositions

Compare A `04233f62e6bab363688ef8c2f09bfa7d0c0db644` with
B `fa66becba34b73e13c64bb0a00811202ab6ba678`
([decision 2151](../../../decisions/2137_composed_record_fields.md)).
Use the shared Apple M2 Max on macOS with pinned OxCaml 5.4.0+ox.
Build `agda-oxide/bin/agx.exe` with Dune. Each invocation starts a new
process, including all imports. Set `ROOT` to Cubical revision
`f92da774dd687f717fd0db4e095768e1b73c7a8f` with its original library
flags. All files here are under `Cubical/Data/IterativeSets/`.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Cubical/Data/IterativeSets/$FILE"
```

## Newly accepted modules

The default limits apply throughout. A exhausted its budget on
`Sigma.agda`, so its cost cannot serve as a speedup baseline.

| File | Version and mode | Outcome | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Sigma | A reference | Resource exhausted | 40.81 | 38.61 | 510558208 | 372767074825 |
| Sigma | B reference | 22 definitions | 2.17 | 1.47 | 158810112 | 13444734191 |
| Sigma | B cached | 22 definitions | 2.49 | 1.83 | 160186368 | 13471637073 |
| Sigma | B native | 22 definitions | 2.87 | 1.84 | 160317440 | 13468456576 |
| Sigma | B projection | 22 definitions | 2.64 | 1.77 | 161382400 | 13535041706 |
| Fiber | B reference | 2 definitions | 1.46 | 1.41 | 150847488 | 13399182340 |
| Fiber | B cached | 2 definitions | 1.45 | 1.41 | 150716416 | 13415559712 |
| Fiber | B native | 2 definitions | 1.45 | 1.42 | 150831104 | 13405453124 |
| Fiber | B projection | 2 definitions | 1.68 | 1.54 | 149143552 | 13476685258 |

The four outputs for each file matched byte for byte. Agda 2.8.0
accepted both original files with `agda --no-default-libraries` from
a scratch copy of the same Cubical root. The SHA-256 digests are
`630c881b3f2ded656a1e7689dec8a4b94eddac1f43a81f76215d2bc77667189b`
for Sigma and
`2a3077f3f96d5cac95edc310dca72af5bf1929e632b993acebccf8c34e691678`
for Fiber. Fiber imports Sigma.

## Equal-output control

All four reference runs on `Sum.agda` returned identical output
reporting 14 definitions. The process order was A, B, B, A.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 4.45 | 3.68 | 156581888 | 29911235611 |
| B | 4.13 | 3.62 | 155779072 | 29916914146 |
| B | 3.68 | 3.47 | 155582464 | 29882254751 |
| A | 3.29 | 3.18 | 156336128 | 29874005080 |

B averaged 0.90% more wall time, 3.35% more user CPU time, 0.50% less
peak RSS and 0.023% more retired instructions. Times trended down across
the run on this shared host.

## Negative controls and remaining costs

The native composition test duplicates the result of a pair of
projections 20 times. A exhausted its default budget on the reduced
source. B and Agda 2.8.0 accepted it. At depth one, returning a constant low bit
instead of the second projection conflicts with the required high bit.
Returning a constant high bit leaves that projection unsolved. Disabling
record eta also blocks inference. All four B modes and Agda 2.8.0 rejected all three.

The reference evaluator also accepted Base (81 definitions) and
OrderedPair (10). W still exhausted its step budget in 9.04 s. The
external 5,600,000 KiB RSS guard stopped Universes/Closures after
78.80 s. We stopped a separate Pi run at 34.82 s with peak RSS
2,563,407,872 bytes. Both interrupted checks remain inconclusive.

Diagnostic experiments on the earlier `5be1a331` tree kept
constructor obligations pending and reached `pair≡` in W. Sharing
bounds more widely in lossy mode grew peak RSS to 5,883,346,944
bytes before the guard stopped one run. Neither experiment changed B.

## Upstream Cubical coverage

The [previous 821](../2026_12_16_suspension_edge/checked.txt) and
[the new paths](additions.txt) bring the [cumulative list](checked.txt)
to **823/1,257** (65.47%). The combined build at 8f340336 checked both files
with the original include root and default resource limits.
See the [integrated runs](integration.tsv) for all four modes.
