# Determine constructor parameters and compare local families

## Omitted constructor parameters

At 49176fdf, while constraints are pending, allow a fresh omitted
constructor result parameter to use the complete context as well as
a weakened one. This solves the projection in a witness type before
generalization makes its index rigid. Keep the birth and written-variable
guards. The constructor must still target the declared parameters.

In Graded.TypeTheory, Graded/Modality/Morphism/Configuration.agda
advanced from line 65 to line 136. No coverage credit at that point.
Agda 2.8.0 double-checked the reduced two-witness application and
rejected sharing one witness or writing the wrong generalized parameter.
The native suite passed 117 cases.

## Local families

At a475f515, after ordinary conversion fails, use the type of the
same in-scope rigid variable to compare the two argument spines.
A record argument can then use eta at its actual type. Demand a sort
at the end of the spine and do not defer face constraints. This path
does not compare applications of different families.

Agda 2.8.0 and all four modes agree on unit eta and four negative controls
without eta, with different field values, different constructors or
different heads. The core and elaboration suites passed 2,114 cases in
the isolated build. See the [fixture and controls](../bench/history/2026_12_15_local_families/README.md).
