# Boolean field boundaries

[Decision 2298](../../../decisions/2298_boolean_edges.md) adds Bool to
the argument splits checked at each edge of a projected square. Compare
release binaries mix2 (the checker of 2296) and face2 (the change on
ee3e74aaf). Each [sample](runs.tsv) runs a fresh process on the shared
M5 Pro with one job, compact diagnostics and the default budgets.

Use the square regression with a constant line and no loop parameter.
Repeat as edge1 through edge384. SquarePlain uses the identity on Bool
and one clause returning the unsplit variable. SquareNat uses Nat in
place of Bool, a base function defined by zero and suc and separate
clauses returning zero and suc n. The new Boolean split itself failed
before the fix and is excluded from the comparison.

All reports matched at 773 and 774 definitions respectively. Mean
instructions grew 3.17% for the unsplit Boolean functions and fell 0.21%
for the naturals. Peak RSS grew 0.47% and 0.32% respectively. Elapsed
times of 0.01–0.03 seconds were too short to assess speed. The added
inspection of a possible Boolean split also affects unsplit functions.
