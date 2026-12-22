# Classify the parsing failures in From Nothing and Gentle Reflection

Keep the [inventory](../bench/history/2026_12_22_cast_deterministic/projects.tsv)
unchanged. Under [3579](3579_agda_accepted_coverage.md) the rates are

| Project | All files | Agda rejects | Among accepted files |
| --- | ---: | ---: | ---: |
| from_nothing | 6/7 (85.71%) | 1 | 6/6 (100%) |
| gentle_reflection | 0/2 (0%) | 2 | N/A (no accepted files) |

Run Agda 2.8.0 once per file in fresh exports of `dab66f9bd` and
`49f9b4513` respectively. Neither project has a library file or
manifest flags. Use `--no-libraries -i Solutions` for From Nothing and
`--no-libraries -i . -i ../standard_library/src` for Gentle Reflection
with standard-library at `2a5a0dec0`. This covers both explicit settings.

Agda accepted the five numbered solutions and `Everything.agda`.
The three other checks exited 42 with a parse error.

| File | Agda position and token | First ag2o diagnostic |
| --- | --- | --- |
| Solutions/HelloWorld.agda | 13.5 `IMPORT` | 13:1 unsupported pragma |
| gentle-intro-to-reflection.lagda | 1216.30 `in` | 183:13 expected a name to define |
| tangled.agda | 529.30 `in` | 297:3 expected a name to define |

Release `1babe8273` checked each file separately with one job, compact
diagnostics, manifest roots and default limits. Reference, cached,
native and projection agreed byte for byte on stdout and stderr for
each file, with the same six successes as Agda. The earlier failures
in the reflection tutorial leave diagnostic parity open.
