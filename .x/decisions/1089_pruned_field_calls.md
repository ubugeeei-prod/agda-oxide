# Recover the value of an out-of-scope field alias

A pattern lambda can introduce a field as a function of the surrounding
parameters. The original call can mention a parameter that pruning has
removed even though the computed projection only uses the record.

Try the original call first. If renaming it fails and its result is a
rigid projection, restore the traversal depth and try that projection
with exactly the same inverse substitution. Keep the work charge.
Dropping the record itself must still prevent the assignment.

The small eliminator example agrees with Agda 2.8.0 on the valid
projection and a wrong field. Presheaf.KanExtension progresses from
line 187 to line 271. That file is still outside the coverage count.
See the [paired runs](../bench/history/2026_12_13_lossy_unification/README.md).
