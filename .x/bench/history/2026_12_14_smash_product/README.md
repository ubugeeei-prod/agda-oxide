# Smash product and associativity

The unmodified `Cubical/HITs/SmashProduct/Base.agda` in f92da774
passes with 197 definitions under the default limits. Agda 2.8.0
accepted it with the library flags. Ag2O checked the file separately
in reference, cached, native and projection modes. Together with
[cardinal arithmetic](../2026_12_14_cardinal/README.md) this brings
the lower bound to 748 of 1,257 (59.51%).

Run `ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/Cubical/HITs/SmashProduct/Base.agda`.
The [constant family change](../2026_12_14_constant_path/README.md)
reached the square declarations. [Parameterized cube checking](../../../decisions/1144_parameterized_cubes.md)
then reached a separate large computation while inferring a first
projection. One exploratory run was interrupted above 20 GB of RSS.
[Skipping that unused value](../../../decisions/1145_projection_types.md)
let the first successful build finish even at 37.3 million steps,
with peak RSS 1,704,902,656 bytes. It checked the same source at
the default budget. Interrupted probes and modified files are
excluded from coverage.

## Equal-output controls

On Apple Silicon with the pinned compiler run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact FILE`.
After one warmup pair alternate the order for seven pairs. Other
checks ran concurrently. The table reports medians. A displayed
0.00 falls below timer resolution.

* For [squares](squares.csv) use the parameterized cube test from
  [datatypes_test.ml](../../../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml).
  Name the file and module repeated. Remove the cell declaration
  and its clause. Repeat the parameterized module as R0 through
  R127. Each process reported 1,280 definitions.
* For [projections](projections.csv) use the first projection test
  in [heads_test.ml](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml).
  Name the file and module projections. Repeat the signature
  `read : I → Bool` and body `read i = walk 10000 i .fst` with names
  read0 through read11. Each process reported 15 definitions.

| Input | Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Squares | 601 | 0.05 | 0.05 | 25,067,520 | 431,147,414 |
| Squares | 605 | 0.06 | 0.04 | 25,165,824 | 430,860,609 |
| Projections | 605 | 0.06 | 0.04 | 30,162,944 | 464,364,749 |
| Projections | 608 | 0.01 | 0.00 | 10,993,664 | 63,391,817 |

601 adds constant families to 4b02ab35. 605 also includes the
cardinal level rule and the new square and cube checks. The
square control used 96 KiB more peak memory and 0.01 s more wall
time. 608 adds the projection change to 605. It reduced retired
instructions on that control by 86.3% and peak memory by 63.6%.
