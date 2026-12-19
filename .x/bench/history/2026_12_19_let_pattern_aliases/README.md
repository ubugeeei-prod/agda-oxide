# Let pattern aliases

[Two ABBA rounds](controls.tsv) compared `fe9db6e53` (A) and the
let alias change (B). Each fresh release process checked 222 definitions
in Cubical Mini `Meta/Record.agda` with the [prepared imports](../2026_12_19_cubical_mini_discreteness/README.md),
reference mode, one job and the default limits. The module includes
local let declarations. Mean user CPU rose from 2.345 to 2.348 seconds.
Peak RSS rose from 162,430,976 to 162,463,744 bytes. Concurrent package
checks contribute noise. No speedup is inferred.
