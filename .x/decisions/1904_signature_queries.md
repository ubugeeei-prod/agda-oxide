# 1904. Let getType inspect a closed signature

The [Agda unquoter](../fixtures/git/agda/src/full/Agda/TypeChecking/Unquote.hs#L927-L936)
quotes the signature after instantiating the definition. For zero free
module parameters, use the checked term so a tactic sees the declared alias
before evaluation unfolds it. Keep the opaque value for applied module
parameters and terms that the TC reflector cannot represent. Those cases
can still feed unify, but inspection remains unsupported.

Agda 2.8.0 with double checking and all four evaluators accepted a tactic
that identifies a named alias and inspects the domain and codomain of suc.
They rejected a variant expecting the unfolded name. The old checker
stopped at inspection in both cases. All 64 metaprogram cases including
the differential suite and 94 instance cases passed.
[Measurements](../bench/history/2026_12_15_signature_queries/README.md)
cover the existing round trip through unify.

In Agda Prelude, deriveQuotable now clears Bool. The next declaration
fails resolving the recursive List instance. No package count changes here.
