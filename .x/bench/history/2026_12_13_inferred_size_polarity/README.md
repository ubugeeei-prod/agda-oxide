# Polarity of inferred size parameters

On Darwin arm64 and OxCaml 5.4.0+ox, compare the development CLI at
`07bd2078` with [the inferred-size change](../../../decisions/0884_inferred_size_polarity.md).
Both builds accept the standard library v2.4 Stream and Colist modules
under the same package flags. The command from the repository root is

```sh
/usr/bin/time -lp _build/default/agda-oxide/bin/agx.exe check --jobs 1 \
  --include .x/fixtures/git/standard_library/src \
  .x/fixtures/git/standard_library/src/Codata/Sized/Stream.agda \
  .x/fixtures/git/standard_library/src/Codata/Sized/Colist.agda
```

Check both summaries byte for byte (62 and 67 definitions). Start a fresh
process each time. After one warm-up per build, alternate order across
[nine pairs](control.csv). The medians include startup and imports.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 1.27 | 1.20 | 183,123,968 | 10,561,364,953 |
| After | 1.29 | 1.21 | 183,664,640 | 10,562,511,600 |

Wall time increased by 0.02 s, user time by 0.01 s, peak RSS by 528 KiB
and instructions by 0.011%. Other checks ran concurrently. The newly
accepted bisimilarity proofs are excluded from this comparison.
