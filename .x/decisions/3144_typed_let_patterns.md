# 3144. Resolve overloaded record patterns in typed let bindings

A record and a datatype may export the same constructor spelling.
For a typed local function, recursively retain only record candidates
in the actual clause nodes and resolve them against the domains.
Check the field patterns and reject literal, absurd, dot and outer
as-pattern arguments. Preserve the stricter test on every candidate
when inferring a lambda without a signature. Ordinary functions
keep the full set of constructors.

Can the mixed-name diagnostic identify the data domain directly? See the
[measurements](../bench/history/2026_12_21_typed_let_patterns/README.md).
