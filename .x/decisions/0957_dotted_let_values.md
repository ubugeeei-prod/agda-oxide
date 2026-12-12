# Check dotted let values in the captured context

Agda 2.8.0 applies the binding's modality to the existing context in
`checkLetBinding'` in `Agda/TypeChecking/Rules/Term.hs`. In particular,
System.Random uses an irrelevant record field in the proof of a local
bound. The rule for [ordinary definitions](0471_irrelevant_definitions.md)
still applies to top-level and where clauses.

For the value of a dotted let, copy the context with relevance restored
on captured binders. Keep erasure, names, values and de Bruijn levels.
This context ends at the value, before the next binding or body. New
parameters and lambda binders retain their own modality. Raising the
global erasing depth would incorrectly admit their relevant use.

Agda 2.8.0 with `--double-check` and agx agree on 13 reduced sources.
Four use outer evidence in a value, including a constructor field and a
nested let. Nine reject leaks, erasure violations or new irrelevant
parameters. The executable tests cover the boundary and the colocated
safe specification proves the visible result of advancing a record.
All four agx evaluators agree on System.Random (38 definitions),
Effect.Monad.Random (93) and Effect.Monad.Random.Instances (26).
[Prefix measurements](../bench/history/2026_12_13_dotted_lets/README.md)
cover ordinary declarations.
