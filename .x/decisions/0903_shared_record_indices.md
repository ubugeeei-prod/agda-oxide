# Match first projections across different record parameters

The two inputs of `Eqs` at line 43 of
`Data.Container.Indexed.Relation.Binary.Pointwise` have a common
command type and different subtree families. The old index split
required conversion of the entire pair types to identify their first
projections. Distinct subtree families prevented that conversion.

Keep the existing fast path for convertible record types. If it fails,
consider just the same first projection from two distinct variables of
the same eta record. Reconstruct each field domain through its own
constructor parameters. Require conversion of the domains and of the
equation type when available. These comparisons cannot assign metas.
The projection and both binders must be relevant and unerased. Reject
a dependency cycle through the current slot types before refining.
The existing refinement preserves each remaining field and reevaluates
its type in the updated context.

The first field needs no earlier arguments. Later fields could require
transport between different prefixes, so this extension leaves them
alone. It also conservatively declines some erased examples Agda
accepts, including a record with an erased key. Those cases would
need separate quantity checks.

Agda 2.8.0 and agx accept both orientations, and the `keeps-right`
proof checks by reflexivity under `--safe --without-K`. Both reject
using the other family's payload, repeating the same equality split
without K, matching a key without record eta, and treating an inhabited
indexed family as empty. An independent clash in a later Boolean
index still justifies an absurd clause.

At standard library revision `2a5a0dec0`, three roots that previously
stopped at line 43 now check.

| Root under `Data.Container.Indexed.Relation.Binary` | Definitions |
| --- | ---: |
| `Pointwise` | 10 |
| `Pointwise.Properties` | 4 |
| `Equality.Setoid` | 6 |

[Cost of the additional refinement](../bench/history/2026_12_13_shared_record_indices/README.md)
