# Retry coverage when a local index is still open

The use of a local helper can determine that a missing case has an
empty telescope. If a bound argument still has a meta in its type,
let the existing local split postponement roll back and retry the
definition. The final attempt must still prove coverage. No case is
marked unreachable on the strength of an unsolved index.

Agda 2.8.0 with `--double-check` and the new checker accept the
reduction at `P (suc m)` and reject it at `P m` for missing coverage.
The clauses, abstraction, metas and elab suites passed. The pinned
NonCumulative Unascribed Equivalence soundness check moved from line
156 to an undecided constructor at 220. It is still excluded.

The control was slower by 0.0925 seconds of user CPU on average, with
about 0.1% more retired instructions. The added work runs only on
the missing-case diagnostic path. The effect on repeated failed local
checks has not been isolated.

See the [control measurements](../bench/history/2026_12_18_retry_local_coverage/README.md).
