# Check path fields under a natural number split

SmashProduct.Induction defines the first projection of a path
uniformly and the second separately at zero and successor. At each
endpoint of the outer path, the second projection stays blocked until
the number is known. This projection is itself a path.

Use the same context refinement as for function fields. Require a
direct split before the outer path, on a relevant natural variable
with both constructor branches and no index refinements. Evaluate
the field and the expected value again under each substitution.
Compare the two paths at a fresh coordinate, with a distinct fresh
predecessor in the successor case. Testing just the endpoints of the
inner path would admit a constant with the same corners as a loop.

The [tests](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
let the number determine both the record's element type and its
target. Replacing either clause by a constant path fails at the
second outer endpoint. Agda 2.8.0 with double checking agrees on the
reduced examples. Other case trees keep the generic comparison.
See the [library replay](../bench/history/2026_12_14_smash_induction/README.md).
