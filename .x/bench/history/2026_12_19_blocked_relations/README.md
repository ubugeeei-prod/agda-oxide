# Retry proof macros that block on applied relations

The [retry rule](../../../decisions/2812_blocked_relations.md) gets past lines 240 and 241 of Cubical Mini's
Data.Nat.Order.Base. A diagnostic export ending at line 506 checked
131 definitions. The composition at line 509 still required investigation
after a run grew to 4.4 GB RSS in 23 s and was stopped. No partial
source contributes to coverage.

[Eight fresh checks](controls.tsv) of Data.Nat.Solver in reference
mode returned 79 definitions with one job, compact diagnostics and
default limits. A is 5bb3243ef and B adds this change. Mean user
time rose from 3.785 to 3.798 s. Maximum RSS was 191,119,360 and
190,496,768 bytes respectively, alongside other package checks.
Fifteen release elaboration suites and the lint alias passed.
