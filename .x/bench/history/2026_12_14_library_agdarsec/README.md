# Complete agdarsec source replay

All 27 agdarsec source files passed in fresh processes on ag2o790.
Of those, 23 were already in the [previous 2,790 paths](../2026_12_14_library_recursive_helpers/current.txt).
The [four additions](additions.tsv) bring the cumulative lower bound
to [2,794 of 9,424 files](current.txt) (29.65%) across 47 projects.

The [parser combinator batch](../2026_12_14_library_parser_combinators/probes.tsv)
reported six arguments to a module expecting four. The module
applications now treat `[ Position ]` as one argument.

| Newly checked module | Definitions |
| --- | ---: |
| `Text.Parser` | 184 |
| `Text.Parser.IO` | 2 |
| `Text.Parser.Polymorphic` | 107 |
| `Text.Parser.Polymorphic.IO` | 104 |

The [complete probe log](probes.tsv) records the 27 files.
The [CLI records](cli.json) preserve the argument lists with the
executable path relative to the repository root, exit status and both
output streams. Every invocation exited with status zero, the expected
path and a definition count. Three checks emitted deprecation warnings.
`Text.Lexer` at 52:29 and `Text.Parser.Position` at 24:19 use
`_==_`. `Text.Parser.Combinators` at 258:43 uses `List.any`.

## Inputs and replay

The [fixture manifest](../../../fixtures/manifest.json) lists `src`
as the sole agdarsec coverage root. Its 27 tracked files are all
`.agda` sources. The checkout, tracked paths and coverage inventory
agreed exactly. This count covers agdarsec's source tree. The standard
library supplies imports and is outside the denominator.

| Clean checkout | Revision |
| --- | --- |
| agdarsec | `28c5233e905474f3b02cb97fe410beb60364ba80` |
| standard-library | `2a5a0dec0a3cb5c87468ce101388a513d39dbf10` |

We used ag2o790, built from `306c4050` with recursive local lambdas
(decision 1209) and mixfix module arguments (1210). Its executable
SHA-256 was
`76c74cb938358cb1f8401266cff85e509ac1ccc80d4948af48f90b7991040d50`.

Run once per path with reference evaluation and default checking
limits. At most three processes ran concurrently, each with a
90-second timeout.

```sh
ag2o check --jobs 1 --diagnostics compact \
  --include .x/fixtures/git/agdarsec/src \
  --include .x/fixtures/git/standard_library/src FILE
```

These checks do not establish upstream Agda acceptance. Only agdarsec
received a complete replay in this batch.
