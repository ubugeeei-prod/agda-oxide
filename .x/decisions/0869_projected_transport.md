# Project transport through a record parameter

On the [corrected Cubical checkout](../bench/history/2026_12_12_package_coverage_5a949b42/README.md#cubical-after-the-upstream-correction),
468 modules first stopped at Data.Sum.Properties:298. The goal compares
transport at a path type with transport at a lifted path followed by
the lower projection. The latter uses a larger universe. After
[whole path assignment](0868_record_path_assignment.md), a second example
in Foundations.Pointed.Homogeneous:65 needs the first projection of a
transported dependent pair.

Agda 2.8.0 generates record operations in Rules/Record.hs and waits for
a projection in Primitive/Cubical.hs. For a field whose type is a direct
record parameter, project the base and transport at that parameter's
line and level. Keep the original extent. Inspect the checked parameter
telescope for its universe and abstract both lines at a fresh interval
variable. Charge the projection, telescope and captured environment
against the existing evaluator limits.

Record the parameter positions while elaborating a cubical-compatible
record with relevant, non-erased fields in Set. Require a defined,
unsealed eta record and the exact projection at reduction time. Keep
the original neutral when a field depends on earlier fields or the
parameter sort is unavailable. Computing dependent fillers remains open.

The [source cases](../../agda-oxide/semantics/elab/driver/elab_test.ml) and
Agda with double checking agree on a raised universe, a varying line,
a nonzero symbolic extent, a second parameter, and the first projection
of a dependent pair. Both reject dropping transport for an arbitrary
type and reducing a projection from a neutral no-eta pattern record.
Both accept the unmodified Sum.Properties and Pointed.Homogeneous modules
under their library flags. See the [paired measurements](../bench/history/2026_12_12_projected_transport/README.md).
