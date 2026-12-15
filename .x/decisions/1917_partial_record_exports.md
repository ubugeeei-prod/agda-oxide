# Preserve the outer arguments of a re-exported record module

The [complete application fix](1915_record_submodules.md) skipped
partially applied wrappers. In particular, a trailing instance on
Definition.LogicalRelation remained to be supplied by the importer.

Compare the lexical argument count with the full wrapper telescope.
For fields in their declaring scope restore the longer telescope from
the original projection. The existing copier keeps the unsupplied
prefix and inherits its visibility. Instance search still checks any
omitted instance when the record module is opened.

Agda 2.8.0 and all four evaluators accepted implicit, explicit and
instance applications. All rejected a missing instance, omitted
explicit argument, mismatched index and extra argument. On the pinned
graded type theory fixture Unary advances from line 125 to a pattern
binder at line 302 and remains uncounted. See the
[partial application comparison](../bench/history/2026_12_15_partial_record_exports/README.md).
