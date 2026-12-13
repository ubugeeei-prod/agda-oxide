# Guarded paths and local motives

A proof about conaturals alternates a copattern with an ordinary
path helper. Follow Agda's telViewPath when inspecting the final result
and keep interval applications of mutually recursive functions visible
to the termination checker. Check all implicit path arguments outside
the guard. A call through a nonrecursive projection must still fail.

Use the completed positivity graph to recognize recursive fields through
a defined family. Intersect reachability from the record with the existing
backward search and keep projection identifiers in the session. As in
Agda's isCoinductiveProjection, inspect the field after dropping parameters
and the record argument. For checks inside an unfinished record module
(Agda issue 2975), require a direct mention of that record instead.

A local lambda with a variable followed by a projection can need its
use to determine the record and interval. A two-level constructor split
can similarly need the result sort. Retry pending equations after that
use, then run the usual final coverage, fibrancy and endpoint checks.
Tests include a strict target, an omitted branch, an incorrect endpoint
and unguarded recursive calls. A constructor argument that leaves the
motive ambiguous still fails, with a different diagnostic from Agda.

See the [corpus and timing evidence](../bench/history/2026_12_13_conatural_paths/README.md).
