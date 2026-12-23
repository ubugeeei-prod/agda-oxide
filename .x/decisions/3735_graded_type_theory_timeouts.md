# Replay six Graded Type Theory timeouts with the project library

The [acceptance audit](../bench/history/2026_12_22_agda_acceptance/README.md)
left 34 files in this package undetermined. Agda accepted five of
the six roots below on a longer run. The remaining outcome, heap
exhaustion in Definable, still says nothing about type correctness.

The [ledger at 0c779b172](../bench/history/2026_12_23_type_topology_sharp_elements/README.md)
has 196 outstanding files in the 47 additional projects. Applying
only these six results to that snapshot gives 136 accepted and
60 undetermined. Keep the 6,760 target and the 6,564 checked paths
unchanged. The two Ag2O reference attempts on Admissible/List and
Nat-plus-infinity/Examples stopped at external memory guards.

## Reproduction

Use clean exports of graded_type_theory at
`fbe73619ae020bee2ca5caabf97903d1eef5df7d` and standard_library
at `2a5a0dec0a3cb5c87468ce101388a513d39dbf10`. Both directories
matched their pinned sources excluding Git metadata and build
output. From the first directory write only the absolute path of
`../standard_library/standard-library.agda-lib` to `../libs`.
Run Agda 2.8.0-3d04bac in table order, keeping the interfaces from
earlier runs, including those built before heap exhaustion.

```sh
rtk proxy /usr/bin/nice -n 16 /usr/bin/time -lp agda \
  --library-file=../libs --no-default-libraries "$file" +RTS -M7G -RTS
```

| File | Exit | Wall s | User s | Maximum RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| `Definition/Typed/Consequences/Admissible/List.agda` | 0 | 4231.62 | 2587.88 | 7122468864 |
| `Graded/Has-box-cong/Definable.agda` | 251 (heap) | 1003.84 | 759.94 | 5436096512 |
| `Graded/Modality/Instances/Nat-plus-infinity/Examples.agda` | 0 | 191.87 | 134.27 | 2996551680 |
| `Graded/Modify-box-cong-or-J.agda` | 0 | 212.25 | 170.52 | 4957847552 |
| `Graded/Modify-box-cong-or-J/Configuration.agda` | 0 | 65.62 | 36.95 | 2736553984 |
| `Graded/Neutral.agda` | 0 | 282.62 | 217.85 | 4269326336 |
