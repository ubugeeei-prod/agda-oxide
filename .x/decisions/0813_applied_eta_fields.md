# Prune an applied field after separating its record's projections

At `26dcda41`, agx left the hole in `cong (λ o → o >>= _)` open at
`Haskell.Law.Applicative.FromMonad` 51:28. In one pending equation the
metavariable takes both the Monad dictionary and a call to the pure
method of its Applicative superclass. The result uses the dictionary
for bind and return. Counting occurrences of the dictionary alone
therefore keeps the extra argument, although the result does not use
the superclass field.

Agda 2.8.0's `MetaVars.expandProjectedVars` expands the record variable
before `MetaVars.Occurs.hasBadRigid` checks the projected head. For the
postponed case above, check field occurrence directly in the quoted
result instead. Sibling projections do not mention the selected field.
A bare record or a use of that field, including under a binder, blocks
pruning. The existing narrowing operation drops the argument and the
ordinary solver retries the equation.

Limit this to one applied field among plain variables, with the whole
record present and the result headed by the same variable. Require a
known projection of a defined eta record with relevant fields. Leave
more general substitutions and multiple applied fields open.

The new `AppliedFields.sibling` in `core/unify.agda` passes Agda's safe
double check. All four agx evaluators accept the proof and the unchanged
agda2hs module. Agda also accepts the package with `--erasure
--no-projection-like -W noUnsupportedIndexedMatch`. Adding
`--double-check --ignore-interfaces` stops in the dependency
`Haskell.Law.Functor.Def` at 15:9 with unsolved metas and constraints.

Differential controls leave the missing summand open in Agda and agx
when the record disables eta, when the equality compares two calls of
the same field and the summand uses that field, or when the summand is
a postulate applied to the whole record. Core tests also cover capture
under a lambda, irrelevant fields and a missing record argument.

[Paired measurements](../bench/history/2026_12_12_applied_eta_fields/README.md)
use equivalent inputs accepted by both builds.
