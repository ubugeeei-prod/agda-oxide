# 2826. Infer path endpoints before checking an induction motive

In S3PushoutIso at 360 the inner induction motive applies a path
variable to an interval. With a flexible carrier the checker inferred
an ordinary function, losing the endpoint equations.

For a lambda and base case followed by an omitted endpoint and an
explicit path, use the expected function domain to constrain that
path first. Require a direct path ending in the hidden variable.
Check independence from the two written arguments syntactically
or by quoting with distinct fresh variables when solved signature
metavariables still mention their context. The ordinary application
checker still checks the motive, base case and result.

The focused test accepts a constant path at the correct endpoint,
rejects a distinct endpoint and reports an unsolved base case.
Agda 2.8.0 agrees on the positive and wrong-endpoint probes. The
elaboration and unification suites passed, as did the lint audit. See the
[control](../bench/history/2026_12_20_cubical_path_motive/README.md).
