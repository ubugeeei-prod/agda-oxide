# Track a record receiver through a local open

Graded Type Theory uses local opens for the fields of its logical
relation witnesses. The size-change checker could follow a direct
projection but lost the same receiver when the field became a local
definition. The receiver can occur before other captured variables,
and a function-valued field may itself be applied.

Record the closure width where the module application already records
the variable's position. Recover only a direct copy of a canonical
relevant field of a non-coinductive record. Require a complete prefix
and a bare rigid receiver. Preserve the projection and actual field
arguments in the shape. The constructor split in the caller supplies
the decrease. The open introduces none.

Agda 2.8.0 and all four evaluators agree on seven probes. A plain field,
an applied field and a receiver before another capture now pass. Direct
projection still passes. Reusing the parent, rebuilding it around an
applied field and opening a computed receiver returning the parent all
fail termination. The elaboration tests and the 218 positive and 391
negative upstream fixtures pass. See the [paired runs](../bench/history/2026_12_15_opened_projections/README.md).

At fbe73619 Definition/LogicalRelation.agda passes upstream. It advances
past the mutual termination error locally but still reports an unsolved
implicit argument at 57:14. No coverage credit is taken for that root.
