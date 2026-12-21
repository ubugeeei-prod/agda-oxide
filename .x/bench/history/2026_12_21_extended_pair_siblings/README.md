# Infer an eta pair with an extended sibling

In the [ABBA control](controls.tsv), A includes the copied pair
and projected call changes on `f0e1d6b70`. B adds this change.
TypeTopology's PerfectMaps checks 399 definitions on both
reference builds. Mean user time was 1.575 s in both. Peak RSS
increased from 150,994,944 to 151,552,000 bytes.

Agda 2.8.0 double checking and both releases accept four small
controls and reject three altered constructor or projection
cases. The direct unification test exercises the narrowed pair
equations. Integrated after `097b32a33`, lint and 2,433 named
cases passed.
