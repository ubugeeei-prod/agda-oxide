# Record updates and reflection in standard-library-meta

[Decision 2123](../../../decisions/2123_reflection_contexts.md)

## Package checks

The three additions bring standard-library-meta from 45 to **48 of 75**
files (64%). Run `reference`, `cached`, `native` and `projection` on each
file. The archived inputs and the fixture paths compared byte for byte.

At the pinned standard library (`2a5a0dec`), classes (`a21d7b5e`) and
meta (`e0a5dd0f`) revisions, use each mode and file separately.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include .x/fixtures/git/standard_library/src \
  --include .x/fixtures/git/standard_library_classes \
  --include .x/fixtures/git/standard_library_meta \
  ".x/fixtures/git/standard_library_meta/Tactic/$FILE.agda"
```

| File | Before at 4a7c9fe7 | Verified build | Definitions |
| --- | --- | --- | ---: |
| ClauseBuilder | Unknown receiver at 105:63 | 3e2f4b20 | 119 |
| Derive | Import of ClauseBuilder at 105:63 | 3e2f4b20 | 48 |
| Existentials | Macro type mismatch at 32:7 | 3e2f4b20 | 16 |

All four evaluators returned identical output per file. ClauseBuilder
also passed in all four modes on 6ae11457 alone. The intermediate
macro fix at 71b116a2 advanced Existentials to a withheld module signature
at 39:9. All revisions above are isolated worktree hashes.
Case, Derive/Show and Derive/DecEq remain blocked by `runSpeculative`.

Upstream Agda 2.8.0 accepted all three files in independent runs using
a private library list and a separate export of the same three pins.
Run `agda --library-file="$LIBRARIES" --no-default-libraries "Tactic/$FILE.agda"`
from the meta library. Adding `--double-check` to the checks of
ClauseBuilder and Existentials stops in the unchanged
classes dependency `Class/Functor/Core.agda:31` on a generalization error
(`Level !=< __DUMMY_DOM__`). All 22 reduced controls matched Agda with
that extra check.

## Equivalent control

Using the same command in reference mode on `Tactic/ByEq.agda` checked
23 definitions with identical output. OxCaml 5.4.0+ox and
`/usr/bin/time -lp` under concurrent load.

| Build | Elapsed s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 4a7c9fe7 | 6.09 | 5.71 | 331382784 | 45697711934 |
| 3e2f4b20 | 6.65 | 6.23 | 331530240 | 45654245167 |
| 3e2f4b20 | 6.43 | 6.09 | 330711040 | 45680697587 |
| 4a7c9fe7 | 5.78 | 5.52 | 331448320 | 45671699816 |

Mean elapsed time increased 10.2% and user time increased 9.7%.
Instructions fell 0.04% with similar peak RSS. The changes address
compatibility. These observations do not establish a speedup.
