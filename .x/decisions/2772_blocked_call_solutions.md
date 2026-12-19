# Share arguments of blocked calls in a full-context solution

The nested function instance at Structures.FinSet:160 applies a
finiteness proof to another such proof. An execution sample showed
the instance assignment spending most of its time in renaming and
collection. The ordinary identity renamer rebuilt shared applications
under the blocked result. Retaining only the original witness call
in instance search still traversed the unfolded argument. Discard
that experiment and use the existing full-context solution reader.

Admit a blocked call whose outermost elimination is an application.
Retain the existing cubical, inference, capture and rewriting guards.
The reader still checks scope and occurrences before it publishes
a completed subterm. Its bounded table belongs to this one solution.
On failure ordinary renaming handles the original value. Keep the
special treatment of projected calls outside this extension.

A test puts a final argument after two copies of a shared graph.
The closed prefixes must be shared and an out-of-scope variable
or the target metavariable in the final position must prevent
the fast read. The [measurements](../bench/history/2026_12_19_blocked_call_solutions/README.md)
include a stopped run and an independent equal-output comparison.
