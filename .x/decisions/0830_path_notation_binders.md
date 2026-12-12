# Check syntax binders as lambdas

At `6812d41e`, `Cubical.Data.Nat.Algebra` stopped at 209:10. The
Prelude notation `x ≡[ i ]⟨ B ⟩ y` supplies `λ i → B` to a step whose
argument is a path. The syntax binder checker only accepted a visible
function type, so it rejected the interval binder.

Use the ordinary lambda checker for syntax binders. The notation already
has a parsed operand, so the body continuation checks that tree in the
extended context. As for an explicit lambda this binds a path variable
at the interval type, checks the body in its family, and compares both
endpoints. It also shares the checks for function binders. Arguments
without binders continue directly to the operand checker.

Agda 2.8.0 accepts the unchanged module with the library flags. All four
agx evaluators check its 162 definitions and agree with Agda's safe
double check on the standalone syntax examples. Copying a path succeeds.
Using a constant one or zero as a path from zero to one fails at the
first or second endpoint respectively. The tests assert the direction
of each mismatch.

Three further importers, `Cubical.Codata.M.M`, `M.Base` under the same
prefix and `Cubical.Codata.M.stream`, now reach a separate conversion
failure at `Cubical.Foundations.Equiv.Properties` 195:74.

[Paired timings](../bench/history/2026_12_12_path_notation_binders/README.md)
cover ordinary syntax binders and an expanded version of the Cubical
proof that both revisions accept.
