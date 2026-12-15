# Bind nested aliases in irrefutable patterns

An as-pattern in a binder gives a name to its current scrutinee. Bind
that name to the same term and type passed to the subpattern. The
subpattern still checks that it can take the record apart. For an
instance field, register the alias as the candidate for that slot.
Fields selected inside it keep their own relevance and visibility.

The [binder specification](../../agda-oxide/semantics/elab/expressions/binders.agda)
relates the alias and projected fields to the original argument. Agda
2.8.0 with `--double-check` and all four Ag2O modes checked its 55
Ag2O definitions. Agda 2.8.0 accepted inner alias shadowing of the
module parameter name and rejected repeated variables in one nested
pattern and a refutable `suc` pattern. The native telescope suite covers
these cases, dependent subsequent parameters and lexical scope.

The original TypeTopology `gist/IntervalObject.lagda` stopped at the
nested alias at line 162 before this change. It now checks 200
definitions with byte-identical output in the four Ag2O modes. The
upstream oracle checked it and its imports from a clean export of
`db9692d2733ffa5dca6256b6ad35e61cc53ccce3` with the manifest flags,
`--no-libraries --ignore-interfaces --double-check` and the `source`
include directory. Follow the [substitution replay commands](1930_type_topology_substitution.md)
with the new path. The Ag2O binary from `34773d409` with this change
had SHA-256
`095f6b9fcaf8721f4d6d80b415a631c15a7c429276ee6b69ebb9635811011a4a`.

`PCF/Lambda/Substitution.lagda` retained its reference check of 121
definitions. `UF/Pullback.lagda` proceeds beyond the alias at line 142
and reaches a separate typing error at line 159 under the default
budget. Count [the verified original](../bench/history/2026_12_15_type_topology_nested_aliases/additions.txt)
using the [replay records](../bench/history/2026_12_15_type_topology_nested_aliases/replay.tsv).

## Pinned conformance follow-up

Run 49533483873 exposed a stale count in shard 5. With the same checker
in all four modes, binders.agda from the parent of 11f5c1dd5 reports 49
definitions and the source with NamedParts reports 55. Pin the latter
exactly. All 31 cases in the shard passed with the updated count.
