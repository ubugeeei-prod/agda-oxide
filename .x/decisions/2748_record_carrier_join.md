# 2748. Retry a single record carrier universe comparison

In Cat.NT the specific extensionality instance for natural transformations
and the incoherent default both survived. Matching the transformation
record had already fixed the levels, leaving one comparison of the same
join on both sides. This prevented the normal overlap rules from running.

When tracking cubical overlap, retry a single unguarded level comparison
at the current depth in isolation. Keep the result only when the retry
discharges the equation without assigning or creating any metavariables.
Keep older equations intact. [Function carrier ranking](2651_function_carrier_overlap.md)
still handles unresolved joins.

Agda 2.8.0 and Ag2O accept the record method with the incoherent
fallback. They reject both a lambda returning the wrong type and
the ambiguity after removing the pragma. The broader question of
multiple pending joins remains open. See the [package run and control](../bench/history/2026_12_19_instance_join_replay/README.md).
