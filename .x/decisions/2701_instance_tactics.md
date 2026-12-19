# 2701. Execute tactics on the chosen instance's hidden arguments

For a candidate with a hidden Nat supplied by a tactic, the checker
used a fresh metavariable but never ran the tactic. This rejected
a standalone read and allowed an expected equality to determine the
answer. Before the change, both `read 5 ≡ 5` and `read 5 ≡ 6`
admitted reflexivity. Agda 2.8.0 rejects the second proof.

Collect the action with its binder environment and typed argument on
commit only. First match the candidate's result, then run the actions
in binder order with the existing tactic interpreter and modality.
This preserves the inferred index captured in the example. Charge
recursion to the core depth budget. Refuse speculative execution and
irrelevant tactic binders. Candidate trials keep their fresh arguments.

The native regression checks the standalone read and both equalities.
Cubical Mini now runs the projection tactic in Structures.n-Type but
still cannot inspect a withheld term. The file remains excluded.
See the [release control](../bench/history/2026_12_19_instance_tactic/README.md).
