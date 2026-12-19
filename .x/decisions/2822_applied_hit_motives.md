# 2822. Compare a constant motive after applying a higher inductive eliminator

A dependent eliminator used as a recursor can receive a constant
motive as an argument. Its result type still mentions the split
variable syntactically. Open the motive at a fresh level and require
the level to be absent from readback before using the
[constant composition rule](2254_parameterised_split_compositions.md).

When the eliminator returns an explicit nondependent function applied
to a nullary constructor, compute the function universe from its domain
and range and apply the original argument after composition. This keeps
the transport of the argument and the result in the evaluator. Resolve
the carrier and base before checking their heads. Compare the complete
system and base as before.

Agda 2.8.0 and all four evaluators agree on the direct and applied
examples, including the rejected changes to the loop on one face. See the
[control](../bench/history/2026_12_20_applied_hit_motives/README.md).
