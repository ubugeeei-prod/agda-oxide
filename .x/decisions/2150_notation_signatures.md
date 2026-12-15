# 2150. Check quantity positions inside signatures and preserve mutual scope

An application in a signature may contain a typed function argument.
Record field signatures can contain erased domains of their own.
Visit these parsed types in the warning audit, marking only positions
that the binder and arrow rules already recognize. Keep the check for a
misplaced attribute on a clause. The two new fatal-warning tests failed
with MisplacedAttributes before this change and pass with Agda 2.8.0.

In Equality, a mutual block places a private postulate after a definition
that uses it. Register the postulate in the signature pass so the body
can refer to it. Keep declaration order within that pass. Agda 2.8.0
with double checking and all four evaluation modes agreed on a valid
forward use and rejected a result mismatch, a safe postulate and a
signature referring to a later postulate.

The [fixture checks](../bench/history/2026_12_16_notation_signatures/README.md)
also exercise the [instance index](2149_instance_index.md) and
[relevance](2147_relevance_attributes.md) changes. The larger Equality
module and Cubical Mini's Adjunction remain outside the verified list.
