# Bind one proof variable without inspecting it

Calf.Phase.Closed uses a proof parameter under a postulate on the left
and passes it to a proof-taking continuation on the right. Agda 2.8.0
with --double-check accepts both this module and a reduced example.

Extend [2419](2419_set_rules.md) only for an irrelevant proof argument
whose retained witness is an unbound variable of the rule telescope.
Confirm Prop at the domain and at that variable. Compile a variable
pattern to capture the whole erased operand. The evaluator does not
branch on its witness. Keep the usual check that all variables are bound.

The rewriting tests cover the continuation example, a fixed proof and
a repeated proof. The latter two remain unsupported, as do arbitrary
irrelevant Set arguments. See the [control measurements](../bench/history/2026_12_18_proof_patterns/README.md).
