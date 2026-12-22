# Match rewrite rules under lambdas

`rewriting/AbstractBindingTree` in abstract_binding_trees states its
substitution laws as rewrite rules over functions, such as
`` ` 0 • ⟰ (ren ρ) ``. Agda 2.8.0 accepts it. ag2o stopped at its first
rule with "a rewrite rule that matches a function", because
[decision 0567](0567_rewrite_rules.md) covered first-order patterns only.

## Patterns

Follow Agda's `patternFrom`. A pattern at a function type is matched
under a lambda (`PLam`): apply the value to a fresh local and match the
body. Under lambdas, a local matches itself (`PBoundVar`), and a variable
applied to distinct locals is solved by abstracting the value over them
(`PVar i bvs`). The match is undecided if the value uses another local or
a form that cannot be read back without its context level. Refuse other
applications of a variable, irrelevant arguments under a lambda, and
projection patterns.

A defined function at a function type now matches through its
eta-expansion like any other pattern. Only a postulated head keeps the
direct comparison of its name and captured arguments.

An abstract function outside its block has a checked, hidden body. Agda
treats its application as neutral, so accept it in a pattern. A function
that is still being checked is refused as before.

If a rule for an abstract function waits for a metavariable, the
application waits for it too. It was previously marked as stuck on the
undefined function, so comparison matched its arguments too early.

## Calls that a rule changed

Agda reduces a call by its clauses before it tries rewrite rules. A
clause split reads the goal back and substitutes the pattern. With a rule
`r t ↦ r' t`, the goal `F (r t)` was read back as `F (r' t)`, and the
split `op a` then computed the wrong clause. Keep such a call as a
`VCall`, and let signature readback return the call. The unit case
"should reduce a split call by its clauses before its rules" covers it.
Pinned Agda agrees with both its accepted and its rejected variant.

## Modules and proofs

`eval_repeats` compares repeated variables and literals,
`eval_abstractions` solves a variable over locals, and
`rewriting_patterns` compiles a left-hand side. Their Agda files specify
sound abstraction, cautious refutation and matching up to eta. They are
proofs about models, not refinement proofs of the OCaml code.

The [measurement](../bench/history/2026_12_22_higher_order_rewriting/README.md)
lists the checked files.
