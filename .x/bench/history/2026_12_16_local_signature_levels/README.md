# Sealed local signature levels

[Decision 2220](../../../decisions/2220_local_signature_levels.md)

Agda 2.8.0 accepted Equality's `src/H-level/Closure.agda` with
`--no-libraries --no-import-sorts --erasure --hidden-argument-puns
--warning=noUnsupportedIndexedMatch -i src`. On this revision Ag2O
progressed from 692:5 to 977:22 in reference, cached, native and
projection modes. This is an intermediate diagnostic, excluded from
the package count.

## Equivalent control

Use `/usr/bin/time -lp` on macOS arm64 with pinned development builds,
`check --jobs 1 --diagnostics compact --eval-mode reference`, including
only the fixture's `src`, on `src/Extensionality.agda`. A is the
pre-change build with extra diagnostics on signature failure. B uses
the shared levels without the diagnostic probe. All 16 runs produced
byte-identical successful output for 225 definitions.

Across two ABBA BAAB rounds the median elapsed time regressed from
1.68 to 1.98 s and user time from 1.63 to 1.70 s. Elapsed samples
spanned 1.49 to 3.03 s under concurrent work. Median RSS rose 0.10%
and retired instructions fell 0.034%. Retain this change for correctness
and make no speed claim.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 2.12 | 1.76 | 167804928 | 16656772807 |
| B | 3.03 | 1.69 | 167985152 | 16653601133 |
| B | 2.61 | 1.71 | 168230912 | 16653548683 |
| A | 2.01 | 1.73 | 168263680 | 16656118728 |
| B | 1.78 | 1.72 | 167936000 | 16656351374 |
| A | 1.62 | 1.58 | 168574976 | 16654830875 |
| A | 1.51 | 1.47 | 167804928 | 16644916855 |
| B | 1.49 | 1.46 | 167952384 | 16645929397 |
| A | 2.41 | 1.79 | 167870464 | 16651663305 |
| B | 2.37 | 1.83 | 168050688 | 16646690284 |
| B | 2.18 | 1.82 | 168886272 | 16645068020 |
| A | 1.74 | 1.68 | 167985152 | 16643243684 |
| B | 1.54 | 1.49 | 167952384 | 16643340812 |
| A | 1.52 | 1.48 | 167821312 | 16653217388 |
| A | 1.51 | 1.47 | 167755776 | 16640572266 |
| B | 1.51 | 1.47 | 168214528 | 16646702820 |
