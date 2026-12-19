# 2781. Relation instances at two fresh indices

A use of a reflexivity method can leave a relation unknown. Its two
arguments may already occur among the outer variables of that unknown.
Solving the resulting non-pattern equation by abstracting those occurrences
would guess which variables belong to the relation.

Instead, compare the rigid head required by an older equation with the
head required by a trial at two distinct fresh indices. A path type or a
defined datatype keeps its head when the indices are instantiated. Require
the same outer variables in order and two applications at the older use.
Leave guarded equations, rewriting and operand capture alone. Keep the
existing single-index restriction on local candidate heads.

Agda 2.8.0 and the release build accept the projected relation with a
local reflexivity witness alongside path reflexivity. Both reject the
same signature with only path reflexivity. The next question is how to
reflect the record used by the subsequent h-level derivation. See the
[control](../bench/history/2026_12_19_relation_instances/README.md).
