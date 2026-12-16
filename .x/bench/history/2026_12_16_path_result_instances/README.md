# Instance-selected path applications

Compare `0d76aa22` against the [instance lookup change](../../../decisions/2183_path_result_instances.md)
on macOS arm64, Apple M2 Max, OxCaml 5.4.0+ox. Build
`agda-oxide/bin/ag2o.exe` with four Dune jobs.

## Original source

Use [Cubical Mini at fba95bc96223](https://github.com/cmcmA20/cubical-mini/tree/fba95bc9622375fa5920851f13e7492f1adaf36e)
with its package flags. From the package directory set `FILE` to
`src/Foundations/Path/Base.agda` and use these commands.

```
agda --no-default-libraries FILE +RTS -M3700M -RTS
ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src FILE
```

Agda 2.8.0 accepted the file. The baseline reference check found
no instance of `Comp` at 52.28. All four candidate modes checked
eight definitions with byte-identical output. Run each check as
a fresh process with `/usr/bin/time -lp`. The first reference check
had higher wall time than the other modes for similar user time.
These runs cannot rank the evaluators.

| Mode | Wall seconds | User seconds | Peak RSS in bytes |
| --- | ---: | ---: | ---: |
| reference | 0.81 | 0.17 | 34340864 |
| cached | 0.18 | 0.17 | 34308096 |
| native | 0.18 | 0.18 | 34373632 |
| projection | 0.18 | 0.17 | 34390016 |

## Controls

The expression, head application, heads, instances and metas test
executables passed 426 named cases including differentials.
All four modes agreed with Agda 2.8.0
`--no-libraries --ignore-interfaces --double-check` on the outcomes
of eleven reduced sources.

- Six passed, covering interval application in full and erased
  cubical modes, the right endpoint, a left endpoint law, an ordinary
  function result and an unapplied path.
- Five failed, covering a non-interval argument, a wrong expected
  type, a reversed endpoint, missing evidence and ambiguous evidence.
  For the last, Agda reported unsolved metas and Ag2O reported
  no matching instance.

## Equivalent results

Repeat the Ag2O command in reference mode in baseline, candidate,
candidate, baseline order. Compare standard output byte for byte.
All runs agreed for each of the following original sources.

| Module under src/Foundations | Wall seconds | User seconds | Peak RSS in bytes | Retired instructions |
| --- | --- | --- | --- | --- |
| `Sigma/Base.agda` (29 definitions) | 0.02 0.02 0.02 0.02 | 0.01 0.01 0.01 0.01 | 22183936 22200320 22134784 22118400 | 165365050 165155639 165278484 165235990 |
| `Base.agda` (124 definitions) | 0.18 0.18 0.18 0.18 | 0.17 0.17 0.17 0.17 | 34586624 34471936 34504704 34390016 | 1713404981 1712891023 1713342843 1713805152 |

Mean instructions fell by 0.050% and 0.028% respectively. Mean
peak RSS rose by 16384 bytes on Sigma and was unchanged on Base.
Elapsed time was unchanged at this precision.
