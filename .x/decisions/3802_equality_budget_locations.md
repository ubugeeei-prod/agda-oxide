# Locate the three Equality budget failures

The [survey](../bench/history/2026_12_23_bottlenecks/remaining.tsv)
timed out on eight Equality roots. Replay three with the release
build of `9c9221510`, retaining the checker limits and removing the
wall timeout. An external memory guard of 3,850,000 KiB did not
fire. Each process exited 3 with a resource diagnostic. Other jobs
shared the machine.

Use Equality at `efb85fca746f2164fd345c0ef3345f0167980d3f` and
the standard library at `2a5a0dec0a3cb5c87468ce101388a513d39dbf10`.

```sh
dir=.x/fixtures/git
rtk proxy env OCAMLRUNPARAM=b,o=25 /usr/bin/time -lp ag2o check \
  --jobs 1 --eval-mode reference --diagnostics compact \
  --include "$dir/equality/src" --include "$dir/standard_library/src" \
  "$dir/equality/src/$file"
```

| File | Location | Wall s | User s | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| `Container.agda` | 461:10 | 237.87 | 92.55 | 734,445,568 |
| `Quotient/Families-of-equivalence-classes.agda` | 779:5 | 130.37 | 85.46 | 1,306,492,928 |
| `Univalence-axiom/Isomorphism-is-equality/More/Examples.agda` | 196:5 | 92.28 | 77.59 | 389,070,848 |

Prioritize Container. It still stops at the application of
`Eq.lift-equality` reached by the [outer pair change](3688_outer_operand_pair.md).
The five other timeouts all import Container directly. These are
Container.List, Container.Stream, Container.Tree, Container.Tree-sort
and Container.Tree-sort.Example. The three runs establish no result
for those five importers. Check each independently after Container
passes.

Does the extensionality argument at 779:5 also repeatedly compare
applications of the same function? Leave all eight in the target.
