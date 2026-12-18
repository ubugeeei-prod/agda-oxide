# Close positivity cycles exposed by inferred arguments

The occurrence scan sees solutions of implicit arguments that are
absent from the written call graph. In the regression, `F` passes
`G n X` as the implicit type of `unbox`. The visible edge from
`G` to `F` completes a cycle. Starting a fresh graph search for
`G` while scanning `F` repeatedly re-entered the same component.

Keep the component on Tarjan's stack until the scan has built all
its edges. If it needs an uncached external function, discard the
partial graph and visit the dependency from the component root.
Each retry either visits another function or joins an active ancestor.
The occurrence table receives only completed results. Charge the
component walk and retain the existing scan budget. Repeated scans
can cost more when there are many previously invisible edges.

Agda 2.8.0 with `--double-check` accepts the positive cycle and
rejects a negative occurrence in `G`. The original checker exhausted
9,000 steps on the positive cycle. The test checks the verdicts and
the exact local step boundary in all four modes.

All 11 Miller paths depending on `Unification.MetaRens` exceeded
the corpus runner's 30-second timeout before the change. A separate
reference run of that module was interrupted after four minutes
with more than 5 GiB resident. A sample showed repeated occurrence
analysis and stack scanning. The updated release checked all 468
definitions in 1.30 CPU seconds with 254,394,368 bytes peak RSS.
The remaining ten paths now reach a type comparison in `Decr-Sub`.

See the [control measurements](../bench/history/2026_12_18_positivity_dependencies/README.md).
