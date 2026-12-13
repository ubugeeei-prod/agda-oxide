# Check library options against the supported language

TypeTopology disables inference of absurd clauses. Follow Agda 2.8.0
Coverage.hs by disabling the final emptiness check for a missing case.
Keep split selection and written absurd patterns. Missing constructors,
trailing indexed proofs and copatterns distinguish the modes.

Agda-unimath disables the requirement for unique meta solutions. In
Agda 2.8.0 Conversion.hs the additional first-order shortcut requires
a function marked by INJECTIVE_FOR_INFERENCE or globally enabled lossy
unification. Both remain unsupported. Test an unmarked family with a
hidden argument that cannot be inferred, the explicit solution and the
unsupported pragma. Reject unsolved metas in both modes.

Both projects request automatic inlining. Agda's Inlining.hs marks a
single compiled Done body if some parameter is unused and none is used
twice. Count free occurrences under binders and include module parameters.
Charge work and bound depth before looking through a definition. Reuse
the existing inline table for termination, positivity and rewriting.
NOINLINE clears its entry. Do not infer a mark for a split, a reference
to the current or a later definition, a tactic or an unresolved meta.

Agda 2.8.0 and agx agreed on polymorphic composition, a spare module
parameter, disabling the option, NOINLINE, repeated arguments, complete
use of every argument and direct recursion. A conservative difference
remains for a recursive call in a discarded argument. Agda accepts it
after inlining. agx still checks the call and rejects that example.
