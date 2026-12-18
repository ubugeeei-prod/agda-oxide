# Wait for the domain of pointwise operator sections

Cubical Mini's `Foundations.HLevel.Closure` uses `p #_` in a
pointwise path proof. The corresponding lambda already waits for
the domain of its operand under [decision 2233](2233_pointwise_path_domains.md).
A section needs the same information because instance search
checks the binder's type for candidate fields.

Postpone a trailing section only when checking against an explicit
function from an unknown domain to a path in cubical mode. Replay
the section in the recorded scope. A forced retry goes directly
through tree checking so it cannot postpone the same section again.
The original obligation still requires a checked solution.

Agda 2.8.0 and the local checker accept a single action and reject
absent and duplicate witnesses. The expression, instance and elab
suites pass. The unmodified Closure source now reaches line 120
instead of 57. Its check is still unsuccessful. No new file is counted.

See the [control measurements](../bench/history/2026_12_18_pointwise_sections/README.md).
