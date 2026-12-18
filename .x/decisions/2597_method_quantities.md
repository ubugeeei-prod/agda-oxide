# Inspect quantities inside record method signatures

Cubical Mini's Data.Vec.Interface takes a function with an erased
argument inside the type of a record method. The warning scan already
visits the types of fields and parameters. Visit ordinary method
signatures without tactics as well. Leave annotations on the declaration
itself and unclassified patterns to their existing checks.

[Regression and measurements](../bench/history/2026_12_19_method_quantities/README.md)
