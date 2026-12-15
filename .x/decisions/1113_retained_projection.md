# Select a projected field behind a retained call

In Cubical.Data.IterativeSets.Singleton.Base the projection of an
application evaluates an expensive unused sibling. Under lossy
unification the function value can be a retained call whose image
is the partial definition that builds the pair.

Applying that value wraps the new result again. The immediate
projection discards this outer wrapper. Look for an eligible field
helper in the image, retaining the helper's own call and arguments.
Keep the original function on fallback. The existing arity, visibility,
sealing, rewriting and operand capture checks still apply.

The [evaluator test](../../agda-oxide/semantics/core/eval/eval_test.ml)
compares the full retained call against ordinary projection in all
four modes. Sealing a sibling forces the ordinary path. Running one
step short still reports exhaustion. The [source checks and measurements](../bench/history/2026_12_13_singletons/README.md)
cover the public consequences and a wrong selected result.
