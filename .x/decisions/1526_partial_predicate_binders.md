# 1526. Open the remaining arguments of a record predicate

A partially applied predicate can use two fields of a record at opposite
polarities. In `Cond r x y = x ≡ y → B r → A r`, supplying `D` as field
`A` keeps it strictly positive while supplying it as `B` makes it negative.
The [single-binder check](1135_partial_predicates.md) treated the whole
record as one argument when two binders remained. At `f74e60b09` it
rejected both examples.

Count the missing binders only when the entire clause consists of
binders followed by a body. Keep the existing restrictions on the
definition, its scope and the supplied constructor. Supply fresh rigid
arguments in increasing level order in one evaluator call. This avoids
replaying each partially applied prefix. Extend the occurrence context
and quote under the same number of binders. Each binder costs a step
during the clause walk and a depth slot during expansion. Restore the
saved depth on every exit. Splits, rewrite rules and definitions from
the open block still use the ordinary graph.

Agda 2.8.0 with `--safe --without-K` and all four Ag2O evaluators agree
on the [binary predicate](../../agda-oxide/semantics/elab/datatypes/positivity_test.ml),
the swapped fields and a split on the final argument. The swap identifies
the arrow domain in the first argument of `Pack`. The split reports the
first argument of `Cond`. Moving the predicate into the same mutual block
also rejects the positive field assignment. Predicates with three and
32 missing binders passed. The binary and 32-binder checks used 137 and
377 steps respectively. With one fewer step each returned `Resource`.
Predicates whose clause binds local definitions remain outside this rule.

## Measurements

Compare accepted sources on Darwin arm64 with OxCaml 5.4.0+ox using
`Check.run` in reference mode. The unary input uses `Cond r x = B r → A r`
and `P true` without the equality import. The binary input uses the test
with `Cond r x y = x ≡ y → A r`. Both assign `D` to `A` and `Bool` to `B`
and report nine declarations. Alternate execution order over five pairs.
Each process reuses the input for 1,000 checks after 20 warmups.

| Input and build | Steps per check | Allocated bytes per batch | CPU ms per batch |
| --- | ---: | ---: | --- |
| Unary, f74e60b09 | 79 | 193,424,080 | 62.161, 62.537, 62.052, 63.452, 64.740 |
| Unary, expanded | 79 | 193,320,080 | 63.899, 60.436, 62.885, 62.217, 59.871 |
| Binary, f74e60b09 | 148 | 315,384,080 | 106.903, 105.899, 106.658, 110.938, 108.194 |
| Binary, expanded | 129 | 308,800,080 | 111.974, 105.951, 105.697, 108.993, 105.896 |

Both medians fell slightly, with two slower pairs on each input.
Normalising a predicate can add work when neither field mentions the
datatype. With both fields set to `Bool` and the full binary body, steps
increased from 126 to 136.
