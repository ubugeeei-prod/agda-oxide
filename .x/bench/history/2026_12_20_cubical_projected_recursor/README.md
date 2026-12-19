# Project types from parameterized recursors over compositions

With the [projection change](../../../decisions/2833_projected_recursor.md) on 81d7ec6ef the independent
pair and dependent pair examples check five definitions each. A
six-definition variant wraps the composition in a local call and
uses lossy unification. All three failed on 81d7ec6ef. Agda 2.8.0
and the four release modes accept each and reject changing the
path in the direct and wrapped examples. PinSn still fails at 271.

[Reference control](controls.tsv) on f92da774d Cubical/HITs/S1/Base.agda
checked 86 definitions per fresh single-job run. Mean user time was
2.4625 seconds on 81d7ec6ef and 2.375 with this change. Peak RSS was
303906816 and 303792128 bytes. The slow first A run overlapped other
work. No new file is counted.
