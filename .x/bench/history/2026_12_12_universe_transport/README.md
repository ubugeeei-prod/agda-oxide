# Transport along compositions in a universe

On Darwin arm64, OxCaml 5.4.0+ox, compare the development build at
`e8189882` with [transport across three edges](../../../decisions/0871_universe_transport.md).
Both fresh CLIs returned the same 89-definition summary on the Cubical
v0.9 univalence module, which exercises transport and Glue. An equivalent
invocation from the checkout is

```sh
/usr/bin/time -lp _build/default/agda-oxide/bin/agx.exe check --jobs 1 --safe \
  --include .x/fixtures/git/cubical \
  .x/fixtures/git/cubical/Cubical/Foundations/Univalence.agda
```

After one warm-up per build, [nine pairs](control.csv) alternate order.
Medians include process startup and imported definitions.

| Build | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.10 | 0.09 | 30,310,400 | 814,929,505 |
| After | 0.10 | 0.09 | 30,326,784 | 818,686,723 |

Time medians were unchanged. RSS grew 16 KiB and instructions rose
0.46%. Other validation ran concurrently. The Bool properties module
reaches a later diagnostic, so its elapsed times are excluded.
