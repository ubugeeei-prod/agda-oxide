# Maybe, lists and precategories

The [previous 1,469 paths](../2026_12_14_library_probes/current.txt)
and [27 additional agda-unimath modules](additions.tsv) give a cumulative
lower bound of [**1,496 of 9,424**](current.txt) (15.87%) for the 47 projects.

On ag2o689, `foundation-core/maybe.lagda.md` stopped at 86:69 during a
constructor split without K. On ag2o691, that file checked with 27
definitions, `reflection/erasing-equality.lagda.md` with one and
`lists/lists.lagda.md` with 39. Each of these counts as one path.
The working tree for agda-unimath was clean at the pinned revision
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.

Run the command below from the repository root, replacing FILE with
one path from additions.tsv and using the executable for its build.
The checks used the reference evaluator and default limits. At most
two checks ran concurrently with a 30-second cap per file. Only exit
code zero with a matching checked path and definition count qualified.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/agda_unimath/src FILE
```

| Build | Executable SHA-256 |
| --- | --- |
| ag2o677 | `316054f2da9983ec30bb94ea419e4aeb264a2b47492441db1ab3cee492e581cc` |
| ag2o689 | `1da85021f05fd63d124fc205a278aa94ed01b7dbc9231f3c01b51070e8016050` |
| ag2o691 | `0c3996a3b348889bbea7e0d65be8ad778730c00b51d0a99370fdfcc8a6d065dc` |

This targeted search prioritized dependencies of earlier failures
and their importers. The cumulative list combines separate successful
Ag₂O checks across builds. It makes no claim about upstream Agda verdicts.
