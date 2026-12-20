# 2947. Keep record module aliases under their enclosing binders

An alias of a record module may be declared under extra parameters.
Applying the surrounding module must consume those parameters before
the independent parameters of the projection. Preserve that order by
using the ordinary module copy when the imported scope owns a direct
projection and the alias adds binders beyond the inherited prefix.

The reduced module and import examples agree with Agda 2.8.0 with
double checking, including refusal when a required argument is missing.
Lint, formatting and 1,047 named cases passed. Extra forwarding definitions
have a measurable memory cost on the dense alias workload. Can the same
telescope be shared across these copies without changing field identity? See the
[measurements](../bench/history/2026_12_21_record_module_aliases/README.md).
