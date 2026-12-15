# Preserve record update and reflection contexts in standard-library-meta

## Waiting for a record type

In `Tactic.ClauseBuilder` the type of the environment in a record
update can depend on a later argument. The base of the update was
checked before this argument and its unsolved type was reported as a
non-record. Keep the checked base with the existing record obligation.
Restore the original scope, erasure, compile-time settings and instances
when checking the update. Check explicit fields and inherited fields
using the ordinary update rules. Field names alone do not select a
record for an update. If the base type remains unknown, report an
unsolved constraint.

## Finding the final argument of a macro

In `Tactic.Existentials`, `mk∃` takes a name and returns a tactic.
A tactic is itself a function taking the result hole. Following Agda
2.8.0's `Rules/Application.hs`, locate that last binder before selecting
the arguments for automatic quotation. Expose transparent closed
aliases at the head of the telescope and charge each unfolding to the
evaluation budget. A domain written as a synonym of `Name` or `Term`
still requires an explicit quotation. This rule does not unfold arbitrary
applications in a signature.

## Reflecting signatures inside modules

Agda's `tcGetType` in `Unquote.hs` instantiates the enclosing module
parameters before quoting a type. A reference that supplies a prefix
of ordinary context variables allows the checked signature to retain
its names. Drop that prefix of binders and shift free variables past
the extra local slots. Leave variables bound by the remaining signature
in place. Withhold a signature when a supplied parameter needs a
substitution other than weakening or its syntax cannot be reflected.

## Verification

Agda 2.8.0 with `--double-check` and all four Ag2O evaluators agreed on
seven record updates, nine macro calls and six `getType` checks. Negative
cases include an unconstrained receiver, an incorrect field, an
unquotable name, a domain alias used without explicit quotation and
a shifted index referring to the wrong variable. Native verification
covers the expression and metaprogram suites and 3,000 generated
reflection comparisons.

The remaining metaprograms in `Tactic.Constrs` and `Tactic.Eta` still
depend on a blocked metavariable or an unavailable reflected term.

See the [fixture replays and equivalent control](../bench/history/2026_12_16_reflection_contexts/README.md)
for the checked revisions and measurements.
