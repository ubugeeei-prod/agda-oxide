# Infer path endpoints before splitting nested clauses

The [path change](../../../decisions/2831_mapped_endpoints.md) checks the reduced dependent congruence
with both direct and computed domains (14 and 15 definitions).
Agda 2.8.0 and all four release modes accept both. They reject
the wrong meridian at the boundary. The same two positive inputs
failed on c9358c708. SphereProduct at f92da774d advances from
348 to 350 and remains outside the ledger.

[Eight fresh release runs](controls.tsv) on Cubical/HITs/S1/Base.agda
checked 86 definitions in reference mode with one job. Mean user
time changed from 2.330 seconds on c9358c708 (A) to 2.335 (B).
Peak RSS was 298729472 and 297500672 bytes.
