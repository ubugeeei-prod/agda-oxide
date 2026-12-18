# Reexported variables in Calf

Two [ABBA groups](controls.tsv) compared release builds at b146176c7
(A) and 228f7729f with field specialization (B). The latter also
includes the inherited carrier fix. Calf.agda checked 66 definitions
in each run. Mean user CPU rose from 3.915 to 3.950 seconds and
maximum RSS from 305,430,528 to 305,545,216 bytes under concurrent load.
Each variable now stores one more section identifier.

Replaying all 38 accepted Calf paths in batches of 16 with one job
and compact diagnostics gave identical output with SHA-256
`5036858b48c1bd7ad040cb8f4b7fe41d43fbb7cb2d5c23e03462b374a08e50b0`.
The module application, definition, generalization, declaration,
expression and instance suites passed. Examples.Decalf.ProbabilisticChoice
advances from the declaration in Calf.Step to a comparison on line 65
in the example. It remains uncounted.
