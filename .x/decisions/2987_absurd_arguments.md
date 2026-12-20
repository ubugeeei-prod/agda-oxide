# 2987. Check singleton reflected absurd clauses in argument order

An absurd reflected clause has no body whose index needs the result
of the enclosing application. Delaying its domain check until after
a later argument changes the order of a failing catchTC trial. The
trial then leaves an extra helper in Haskell.Data.Maybe. Recognize
a single absurd clause on the raw constructor spine without forcing
the list in the planner. Leave validation of the clause, pattern
and empty domain to the normal argument checker. Keep the delay for
ordinary clause bodies and for lists with an unknown shape.

The reduced positive case now has 12 definitions instead of 13.
Agda 2.8.0 double-checks the empty case and rejects the inhabited
variant, as does the release checker. Can rollback also discard any
helpers built by a trial that fails after a successful clause check? See the
[measurements](../bench/history/2026_12_21_absurd_arguments/README.md).
