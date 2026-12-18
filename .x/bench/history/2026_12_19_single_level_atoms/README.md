# Single level atoms in instance search

[Restricting open joins](../../../decisions/2616_single_level_atoms.md)
restores the missing instance diagnostic for a generalized carrier.
Fresh reference, cached, native and projection processes all
checked 48 definitions of Meta.Variadic. The source and settings
match the [original run](../2026_12_19_nested_actions/README.md).

The [alternating controls](controls.tsv) compared release A
(d2657b9f5) and B (this change) on the same file with one job,
reference evaluation and default limits. Each process checked
48 definitions. Mean user CPU times were 1.6725 and 1.66 seconds
at 0.01 second resolution. Peak resident sizes were 135,479,296
and 135,692,288 bytes. Other checks ran concurrently.
