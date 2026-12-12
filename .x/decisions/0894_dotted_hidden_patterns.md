# Preserve hidden argument slots around dotted patterns

The standard library writes `.{...}` in `Effect.Monad.Partiality` at
line 448. At `ff0fa3d9` this consumed the next explicit slot. The last
written argument then failed with "too many arguments".

Decode visibility and the optional argument name once for ordinary,
as- and dot-patterns. Place the modifier on the contents. Keep hidden
argument puns exclusive to unmodified names. The clause checker still
has to verify the forced expression after constructor matching, so it
can refer to a variable bound by a later pattern.

Agda 2.8.0 in safe mode and agx agree on six reductions of the case.
Both accept positional and named hidden indices and a named instance
index. Both reject a different forced index, a mismatched argument
name and an out-of-scope expression. The pinned module now reaches
an unsolved constraint at line 649 in `later-hom`.

See the [paired measurements](../bench/history/2026_12_13_dotted_hidden_patterns/README.md).
