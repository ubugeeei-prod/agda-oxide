# Retry implicit equations before the final local split

An enclosing use of a postponed helper can determine its implicit
arguments after comparison has already deferred a data index. Retry
the pending equations before the final split, including in ordinary
modules. Preserve the existing instance pass for cubical declarations.
An inconsistent equation is still an error and every branch must check.

Agda 2.8.0 with `--double-check` and this change agree on the reduction
from NonCumulative Unascribed Equivalence soundness line 220. They
accept the successor index and report missing coverage at a variable
index. The declarations, clauses, abstraction, metas and elab suites
passed. This does not establish acceptance of the entire module.

The control used 0.08 seconds more user CPU on average and 0.12% more
instructions. The cost of retrying a large queue in isolation remains
unmeasured.

See the [control measurements](../bench/history/2026_12_18_retry_helper_indices/README.md).
