# Local interval arguments

Alternate the pinned development binaries at `6c3f95e6` and with
[local interval arguments](../../../decisions/0996_local_interval_arguments.md)
on Darwin arm64. Run each check in a fresh process under
`/usr/bin/time -lp`, discard a warm-up pair and compare stdout
byte for byte in every pair. Both checked the same 64 definitions.
Other work ran concurrently.

```sh
agx check --include .x/fixtures/git/cubical \
  .x/fixtures/git/cubical/Cubical/Codata/Stream/Properties.agda
```

| Median of [seven pairs](pairs.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.16 | 0.16 |
| User seconds | 0.15 | 0.15 |
| Maximum RSS in bytes | 40,878,080 | 40,878,080 |
| Retired instructions | 1,360,773,292 | 1,361,047,078 |

Instructions rose 0.02% on this control. EscardoSIP failed early
before the change, so its execution times are incomparable.
