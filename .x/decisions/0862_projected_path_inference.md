# Check projected path fields as one declaration

Cubical v0.9 `Structures.Pointed` line 38 supplies `uaIdEquiv i j`
for the first projection of a path. Its implicit carrier is determined
by the second projection. Finishing the first generated function
independently rejected this term before the second clause was checked.

Propagate a path-field flag through the generated helpers. Run the ordinary
clause and coverage checks and settle pending constraints. Require all new
metas at the enclosing path's original mark, which covers every helper
and both boundary checks. This keeps local type inference and unrelated
copattern definitions on their existing schedules.

The second projection also exposes a Glue boundary. Its partial arguments
can be equal on every face while differing syntactically at a generic
interval variable. Reuse typed argument conversion for Glue fields just
as for functions. Compare the generated bodies at both endpoints and
keep later interval variables generic. No new reduction rule is needed.

Agda 2.8.0 and the development checker agree on two safe cubical reductions
in `copatterns_test.ml` and reject a wrong point, an undetermined implicit
and a wrong glued value. Both positive controls failed at `938314be`.
The copatterns, definitions and elaboration suites pass, including the
two differential checks. See the [paired control](../bench/history/2026_12_12_projected_path_inference/README.md).

Of 381 earlier failures mentioning line 38, a focused check selected the
seven paths containing `Pointed`, `Structures/` or `Foundations/`.
`Structures.Pointed` now checks all 12 definitions. The other six
reach `Foundations.Pointed.Homogeneous` line 44. The complete package
comparison belongs to the combined run.
