# Record fields at dependent levels

The [previous 2,656 paths](../2026_12_14_library_miller/current.txt)
and [11 additions](additions.tsv) bring the cumulative lower bound
to [2,667 of 9,424 files](current.txt) (28.30%) across 47 projects.

The [Miller batch](../2026_12_14_library_miller/probes.tsv) rejected
both `Level.Bounded` and `Class.Setoid.Core` because a field's universe
depended on an earlier field. Both records explicitly inhabit
`Setω` or its alias `Typeω`. The original modules now check 51 and
207 definitions respectively. Nine more modules that depend on them
also check.

| Project | Previous | Added | Current | Probed |
| --- | ---: | ---: | ---: | ---: |
| agdarsec | 10 | 8 | 18/27 | 10 |
| standard-library-classes | 44 | 3 | 47/98 | 5 |
| standard-library-meta | 17 | 0 | 17/75 | 1 |

## Selection and outcomes

We first checked the two affected modules. We then selected importers
whose known local dependencies had passed, excluding earlier timeouts.
We also rechecked `Reflection.Utils.Debug` because its previous failure
came from `Class.Setoid.Core` in another project. The
[probe log](probes.tsv) records 16 checks. Eleven passed and five
were rejected. None exhausted a resource limit or timed out.

| Rejected module | First diagnostic |
| --- | --- |
| `Class.Setoid.Dec` | Unresolved instance at 16:10 |
| `Class.Semigroup.Instances` | Module in an instance block at 31:3 |
| `Reflection.Utils.Debug` | Import of `Class.Semigroup.Instances` failed at 31:3 |
| `Text.Parser.Monad` | Expected a finite universe at 125:13 |
| `Text.Parser.Combinators` | Irrelevant field in a lambda binder at 129:36 |

## Replay

We used ag2o772, built from `492f615b` with the JIT primitive recursion
change and the `Setω` record check from decision 1196. Its executable
SHA-256 was
`45b5148157302df6f4466bf0fc415e22826d0de176684e81fe50105b9ac5bfc5`.
Each sampled project was clean at its pinned revision in the
[fixture manifest](../../../fixtures/manifest.json).

Run `ag2o check --jobs 1 --diagnostics compact` with one `--include`
option per manifest include directory in order and then the original
path from the log. Each file ran in a separate process using reference
evaluation, default checking limits and a 90-second timeout. Up to
three processes ran concurrently.

Only a successful exit with the expected path and a definition count
contributes to the inventory. These checks do not establish upstream
Agda acceptance.
