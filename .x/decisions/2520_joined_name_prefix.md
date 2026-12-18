# Recover a longer section starting with a complete name

In STLCSubst a standalone ⟦_⟧ shadows the opening of ⟦_⟧ ρ ↘ t.
Agda 2.8.0 accepts the reduced example with both names in scope.
Keep a successful name-first reading and constructor patterns unchanged.
After a failure, include a joined name in the existing bounded retries
when a candidate mentions a stranded part outside the written pieces.
Resolution still requires a unique complete parse. Move section operand
construction to Operators alongside its consumers' entry points.

The regression checks the standalone function, the order of operands
in the recovered section and a wrong result. Operator, notation and
elaboration tests passed. The release build checks all 178 definitions
of STLCSubst.Semantics.Substitutions plus Data.Integer.Properties and
Data.Rational.Solver. STLCSubst.Semantics.Rules still blocks on an
undetermined index in the local helper at line 150.

See the [control measurements](../bench/history/2026_12_18_joined_name_prefix/README.md).
