# Contextual aliases under fatal warnings

Use Cubical Mini at `fba95bc9622375fa5920851f13e7492f1adaf36e`
and Agda 2.8.0. In a scratch copy, Agda accepted
`agda --no-default-libraries src/Data/List/Base.agda`. The unchanged
file has SHA-256
`cdea19ad75f4421431a12d60a0c031cb0326ebc82929bba34cf605ca6b79a158`.
The baseline refused the ordinary variable `as` at 34:14. The patch
reached the independent `CantGeneralizeOverSorts` refusal in
`Foundations/Equiv/Base.agda` at 15:3. This run adds no package success.

The shared Apple M2 Max used pinned OxCaml 5.4.0+ox. Both builds used
69cd74c0 with the instance block patch subsequently integrated in
7d8dbe49. For equal work, set `ROOT` to the source directory and run
fresh processes on the original package with its library flags.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode reference --include "$ROOT" "$ROOT/Foundations/Base.agda"
```

All 12 processes checked 124 definitions with identical output in
[three ABBA groups](samples.tsv).

| Median | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 0.18 | 0.17 | 34078720 | 1709967086 |
| Patch | 0.18 | 0.17 | 33996800 | 1709772631 |

Eight accepted and eight rejected sources agreed with Agda using
`--no-libraries --double-check --ignore-interfaces` and all four local
modes. They cover an ordinary binder, a final argument, an argument
followed by an alias, simple and anonymous aliases, a selection,
qualified access after an anonymous import, an invalid identifier
and malformed targets. With `-Werror` Agda rejects malformed aliases
at the warning and Ag2O rejects them in the parser.

The checker suite, including 12 import and nine cache cases, passed.
The parser and markup suites passed 60 cases and both warning-trigger
suites passed ten. Lint passed. Agda double checked the two colocated
specifications and all four local modes checked them.
