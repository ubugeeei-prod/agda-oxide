# Repeated level applications

On arm64 macOS with OxCaml 5.4.0+ox, compare native `67aa8840` and
[the changed comparison](../../../decisions/1182_repeated_level_applications.md)
using agda-unimath `6ccc9c7`. Each sample runs a new process under
`/usr/bin/time -lp` with `ag2o check --jobs 1 --diagnostics compact --include "$src" "$file"`.
Here `src` is the upstream source directory. The input under
`category-theory` is `isomorphisms-in-precategories.lagda.md`.
All six runs checked the same 120 definitions.

| Version | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Base | 3.72 | 3.66 | 556695552 | 38827018355 |
| Changed | 3.80 | 3.72 | 556728320 | 38839933606 |
| Changed | 3.87 | 3.79 | 557891584 | 38824476888 |
| Base | 3.85 | 3.78 | 559218688 | 38813890370 |
| Base | 3.89 | 3.78 | 559349760 | 38814019700 |
| Changed | 3.73 | 3.66 | 560742400 | 38842038069 |

Median retired instructions grew by 0.067%. Wall times overlap.
`isomorphisms-in-large-precategories` changed from a type error on
line 261 to 95 checked definitions. Its importer
`isomorphisms-in-large-categories` checked all 67 definitions.
These changed results are excluded from timing comparisons.

Thirteen small sources agreed with Agda 2.8.0 under
`--no-libraries --double-check` on five acceptances and eight
rejections. The four rejected `level_*atoms.agda` fixtures still fail.

## Package coverage

The [direct checks](additions.tsv) add 25 original files to the
[previous inventory](../2026_12_14_library_closure/current.txt).
The [combined list](current.txt) covers 2,392 of 9,424 files (25.38%)
across the 47 additional projects, including 1,515 of 3,071 in agda-unimath.

We checked the 25 additions and [seven failed probes](rejected.txt)
with the original sources and imports in separate processes using
the default budget and the command above. The checker included the
[reasoning step fix](../../../decisions/1180_infix_steps.md) and
this level comparison. Its SHA-256 was
`2b07c9547ee8d4cd1933484b7cd2c811f72ff1f4d91659d7a3ae83d0d59e05f9`.
The selection included importers of large precategories and four
order theory files. It measures the combined build. Six checks
stopped at an implicit argument in `functoriality-loop-spaces` and
one in `sigma-decompositions`.
