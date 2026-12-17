# Infer proof domains from the codomain

Calf.Prelude line 13 quantifies a proof without spelling out its domain.
Constraining the domain to a Set universe before checking the function
applications rejected this type under --prop.

Use the existing delayed sort recovery for omitted domains and single
underscore annotations when propositions are enabled. Share a written
hole across its group and recover proof irrelevance on the resulting
binder as for an explicit proposition. Keep the usual diagnostics for
inconsistent uses and unconstrained variables.

Agda 2.8.0 and the expression tests agree on omitted, written and grouped
holes, assignment to an explicitly typed function, the conflicting use
and the unused binder. Calf.Prelude and Calf.Phase.Core pass in all four
modes. The [control runs](../bench/history/2026_12_17_proof_domains/README.md)
cover the previously accepted modules. Support for rewriting in other
Calf modules remains separate.
