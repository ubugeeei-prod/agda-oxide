# Sum types in Cubical.Data.IterativeSets

At [03e0f623](https://github.com/ubugeeei-prod/agda-oxide/commit/03e0f623)
the [inventory](checked.txt) has **811 of 1,257** files (64.52%) from
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
The [addition](additions.txt) is `Cubical.Data.IterativeSets.Sum`.
It exhausted the default budget at `154a029f` and already passed at
`3739e121`. The update records a previously uncounted success.

## Reproduce

Point `ROOT` at the checkout of Cubical with its original
`cubical.agda-lib`. For each path in the inventory run the following
command with default resource limits.

```sh
ag2o check --jobs 1 --diagnostics compact --include "$ROOT" "$ROOT/$FILE"
```

The [previous 810 paths](../2026_12_14_composition_carrier/checked.txt)
all passed again. The replay covered 807 distinct paths in 127 checks,
using direct inputs and modules importing groups of inputs. It also
checked CategorySolver's Solver and Reflection together and
KcompPrelims alongside Sum. The latter pair gave identical output
in reference, cached, native and projection modes. Sum checked 14
definitions both alone and in the pair. No wrapper counts as a file.

Agda 2.8.0 accepted Sum with the pinned library flags. From the root
of the upstream checkout run

```sh
agda --no-libraries --safe --cubical --no-import-sorts \
  -WnoUnsupportedIndexedMatch --guardedness -i . Cubical/Data/IterativeSets/Sum.agda
```

With `--double-check`, Agda stops in the imported Prelude at 588:39
with `ShouldBePath` before it reaches Sum. The inventory measures
normal package checking.

## Other candidates

A scan of source imports identified 25 files outside the previous
inventory with no direct import of another unlisted file. We tried
24 in separate processes with the command above. GroupPath is covered
by a [separate investigation](../2026_12_14_cubical_blockers/README.md).
The [results](probes.tsv) record exit codes. Code 1 is a diagnostic,
3 is resource exhaustion and 124 is an external timeout. The first pass
had a 40 s wall limit. We retried timeouts with 135 s. We interrupted
the two SmashProduct retries (143) when their observed resident sizes
reached 15.8 and 19.9 GiB. Interruptions and timeouts leave the outcome
unknown. Only exit 0 counts.
