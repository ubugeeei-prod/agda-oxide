# Check coinductive paths given by input projections

At `c7f1aa41`, `Cubical.Codata.M.MRecord` stopped at 34:8. Its
propositional eta law returns each projection of an input at every
point of the interval. Checking the two endpoints only needs those
projections, with no unfolding of a recursive definition.

Allow one final interval and require each compiled field clause to
bind its arguments and immediately project the same field from an
earlier variable. Prefix projections must also supply exactly the
record parameters as variables after instantiating solved metas.
Check all clauses before evaluating either face. Keep the result lazy
and compare the observed fields at both endpoints using the existing
telescope. A whole coinductive tail still needs ordinary conversion.

The safe `FieldBoundaries` proofs check the head and tail equations
of the constructor endpoint in Agda 2.8.0 and agx. Source tests cover
both projection syntaxes, a wrong head on either face, a wrong tail
and an unguarded recursive observation. Agda rejects the last for
termination. agx rejects it as unsupported before forcing the body.
General recursive paths such as `CoinductiveContainers` at 103:18
remain unsupported.

All four evaluators check the pinned and corrected `MRecord` and
`Codata.Containers.Coalgebras` roots. See the
[paired measurements](../bench/history/2026_12_13_coinductive_path_projections/README.md).
