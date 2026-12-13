# Look up a named argument after the bound type becomes known

In `Reflection.Utils.TCI`, a do statement obtains a function from
`unquoteTC` and applies its named hidden argument. The continuation
could see an unsolved type. The pending equation equated two actions
whose monads had yet to be determined. Creating a binder with the
requested name would assume the very telescope that lookup must check.

Keep planning after insertion of a relevant instance when the last
operand is the continuation of a bind. The result can then determine
the monad before the continuation uses the bound variable. Preserve
the usual argument order in the checked term.

If a local variable's type still has a flexible head at a named hidden
or instance application and equations are pending, use the ordinary
deferred settling pass. Retry the same application only once the head
metavariable has been solved. This retains the ordinary binder lookup,
visibility, type and instance checks. Other goals still have to be
discharged by the enclosing declaration.

The `NamedContinuation` proof in `expression.agda` checks that a do
block with two possible monads computes to the explicit projections
of the instances chosen by the result. It describes the source-level
law. The [executable checks and measurements](../bench/history/2026_12_14_named_continuation/README.md)
cover the planner and application changes. Better diagnostics for a
wrong named argument after implicit insertion remain open.
