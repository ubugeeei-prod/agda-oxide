# Check a projected family at a fixed index

The restriction law in Sheafification.Base ends at `fst fam patch`.
Its index selects an object through a parameter, several record
projections and earlier constructor fields.

Allow one projection before applying a function field in an ordinary
path. Use the same shape check at the declaration and at the pattern.
Keep the previous square corner rule. A neutral parameter spine can
project fields or apply the parameter to bare fields introduced before
the first interval. Charge each step. Preserve the entire index for
unification without assuming any parameter is injective.

The [datatype tests](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
check the projected endpoint at one, reject a different endpoint and
keep a moving index unsupported. Agda 2.8.0 also rejects the wrong
endpoint. Supporting an index that varies along the interval remains
open. The next obligation in this module is [strict positivity](1135_partial_predicates.md).
