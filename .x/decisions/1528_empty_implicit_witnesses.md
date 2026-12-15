# 1528. Retain empty hidden binders in proof operands

PLFA's `Adequacy` passes `𝔾-∅` as a proof over an empty context. The
checker introduces the expected hidden binder, then checks the name by
inserting a fresh argument. The result types still depend on that
argument through the two environment lookups. In the terminal proof,
a subsequent operand supplies information about the environment.

Check the original operand first. When one freshly inserted argument
remains open, allow it to use the hidden binder already introduced by
the checker. The source name must have an implicit domain whose
constructors are all excluded by the existing index checker. Its
function type must be convertible to the expected type, or both types
must apply the same family to a known argument that depends on the
new binder. In the second case a successful conversion trial must
validate the full function types before the checker fills the argument.

In inferred applications, retry this check after the remaining
operands and their pending equations. Keep the candidate in that
application's scope. Ordinary meta type and erasure obligations still
apply. Parentheses around the proof preserve this behavior.

Agda 2.8.0 accepts the focused checks with a fixed environment and
with an indexed empty domain established by the later operand. Both
checkers reject incompatible environments and unconstrained lookups,
including a later operand that leaves the environment implicit. The
[replay and measurements](../bench/history/2026_12_15_empty_implicit_witnesses/README.md)
record both additional PLFA modules.

Result-first checking of ordinary applications still has cases where a
following operand could establish the environment but leaves the hidden
argument unsolved. The deferred check here applies to the inferred
application path used by the PLFA `with` expression.
