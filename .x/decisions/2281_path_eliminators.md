# 2281. Keep retained path calls under their eliminator

In Cubical GroupPath, `uaGroup e i` evaluated at an interior point runs
the path body of the retained call `uaGroup e`. A metavariable solution
then contains the unfolded body, `ΣPathP … (isoToEquiv-fst …) i`. Applying
that solution at `i0` had to evaluate both retained `isoToEquiv-fst` calls
again, about 520,000 steps, even though the eliminator's left endpoint
was the answer. Agda keeps such a solution folded and reads an endpoint
from the `IApply` elimination.

Under call inference, when path application reaches the body of a
retained call at a neutral point, wrap the value as a retained call of
the eliminator. Its arguments are the level, family, endpoints, original
call and point. Forcing still yields the value computed before. A
solution that renames the whole call keeps the eliminator, so a later
endpoint selects `x` or `y` without evaluating the path. If the call
cannot be renamed, rename its image as before. Keep paths that are not
retained calls, unique inference, line reading, operand capture and
rewriting unchanged.

The [model](../../agda-oxide/semantics/core/eval/eval_interval.agda)
proves that the wrapper forces to the interior value and that endpoint
selection agrees with a path whose endpoints match its type. It checks
in Agda 2.8.0 and in agx's four evaluation modes. Native tests cover both
evaluator entries, the unique mode, readback, a one-step endpoint and
the rename fallback.

[Measurements](../bench/history/2026_12_16_path_eliminators/README.md)
show GroupPath using 38% fewer steps, 33% less user CPU and 41% less
peak memory. `pre-PathPGroupHom` falls from 28.4 to 7.7 million steps.
All 823 modules in the composed record fields list still check with
identical output. Agda reports 94 ms for that definition. What dominates
the remaining 7.7 million steps?
