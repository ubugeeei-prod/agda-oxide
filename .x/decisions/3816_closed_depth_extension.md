# Preserve closed dependency evidence under depth extension

The five fields of the functor in Categories.Diagram.End.Parameterized
at line 186 require a longer dependency walk than an ordinary small
record. A diagnostic run completed 21,923,749 visits before readback
and reached the termination check at line 199.

Prove that increasing the depth of a dependency tree inspection preserves
a positive result through both branches and named dependencies. The
existing retention theorem still excludes reachable pending nodes at
every depth. This is a property of the finite specification. It does
not identify depth with the executable counter for total visits.

Upstream Agda checked the standalone module with --safe --double-check.
The local release checker accepted all 22 definitions in reference mode.
The cost of checking large shared solutions remains open.
