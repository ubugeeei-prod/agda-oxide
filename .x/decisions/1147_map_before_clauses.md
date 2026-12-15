# Let the result determine a map before checking pattern clauses

In `Cubical.HITs.Susp.SuspProduct` the first call to `sq` at 107:24
left a hidden point unresolved. The surrounding `pushoutEquiv` takes
several maps written as holes and two applications of `funExt` to
pattern lambdas. Its result identifies the maps, but checking the
first lambda too early compares a constructor against an unknown map
applied to a constructor.

Keep planning the application when its first operand is an explicit
hole and the last operand contains clauses. Inspect the final operand
once, only after seeing that hole. Check dependent arguments in place
and carry their terms forward, including when a map still has an
unknown codomain. The new branch requires unnamed, explicit, relevant,
non-erased arguments without a custom checker or clauses. Independent
arguments keep their existing scheduling. The expected result can now
fix the map before checking the final clauses.

The [reduced tests](../../agda-oxide/semantics/elab/expressions/heads_test.ml)
expose the same issue without Cubical. Comparing `box (?b x)` with
`?f (box x)` cannot determine the function in general. When the
expected tag determines the identity map, constructor comparison
determines the missing Boolean. Agda 2.8.0 with `--safe --double-check`
accepts this example and rejects a wrong Boolean, a missing case and
an unresolved map. No constructor inversion or fallback assignment
was added.

See the [library check and equal-output comparison](../bench/history/2026_12_14_susp_product/README.md).
