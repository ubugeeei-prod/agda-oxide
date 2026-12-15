# Cubical and injective conversion modules

This compares the native build before and after extracting the projected
system, path, and injectivity rules. Both variants used the same pinned
OxCaml compiler and native flags on arm64 macOS, with decision 1619
already applied. ABBA runs retained the named output of all 252 native
cases, including their existing successful, rejected and fuel-bounded
checks.

The reference retired 3.532–3.539 billion instructions across the
entire suite. The candidate retired 3.534–3.535 billion. Both variants
reported 0.21 seconds of user CPU time per run.

The allocation probe reused 64 registered cases for paths, faces, Glue,
injectivity, interval normal forms, inference and spines. Fifty-nine
cases allocated identical bytes in every run. The four decreases were
8, 8, 16 and 192 bytes. One test of addition inversion allocated 48
bytes more, increasing from 42,072 to 42,120 bytes. The remaining
conversion split will also measure that inversion case.

[Per-case samples](allocation.csv) · [Full suite samples](suite.csv) · [Decision](../../../decisions/1746_recursive_conversion_rules.md)
