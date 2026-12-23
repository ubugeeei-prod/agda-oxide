# Recognize a named result type when comparing partial applications

The self-check of usage_warnings failed at the last rewrite of
one-pass. The result type of written-at is Name, the local alias
for Position → Bool. Spelling out the arrow allowed the original
comparison to find the remaining domain.

Extend the [early split check](2539_partial_split_rewrite.md) at
the end of the supplied prefix. Evaluate a named or applied result
type under fresh variables for the declaration's binders. Charge
for the environment and require a relevant, non-erased Pi. Do not
specialize the domain to the arguments of either occurrence.
The original readiness, scope and fresh-variable conversion checks
still decide whether the occurrences match.

Agda 2.8.0 with double checking and all four release evaluators accept
rewriting repeat suc zero and reject the successor, both with a
direct arrow and with Endo Nat. The previous release rejected the
zero case with Endo Nat. All modes now check the 18 definitions
in the unchanged usage_warnings proof. The abstraction, auxiliary,
clause and elaboration tests passed. The workspace check including
the nested section change passed 544 safe specifications and 8,971
native tests on top of 84395b8cc. Keep results stuck on a neutral
index outside this extension.

See the [control measurements](../bench/history/2026_12_23_partial_result_aliases/README.md).
