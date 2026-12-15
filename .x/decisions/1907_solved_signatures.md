# 1907. Instantiate solved holes before reflecting a signature

A checker can infer Nat in a signature written as List _ without
rewriting the stored type. The TC reflector deliberately refuses holes.
Instantiate solved metavariables on the closed type at the getType
boundary. Leave ordinary names intact, keep open terms opaque and
preserve the existing restriction on module parameters.

Agda 2.8.0 with double checking and all four evaluator modes let a tactic
recognize Nat in that list signature. Requiring List in its place failed
the equality proof. The existing alias and constructor test still passed.
All 66 metaprogram and 95 instance cases plus the upstream 218 positive
and 391 negative fixtures passed. See the
[closed-alias control](../bench/history/2026_12_15_solved_signatures/README.md).

Agda Prelude's Quote module gets through QuotableLessNat and reaches the
TERMINATING pragma at line 86. That pragma remains unsupported. No
coverage is claimed for this file.
