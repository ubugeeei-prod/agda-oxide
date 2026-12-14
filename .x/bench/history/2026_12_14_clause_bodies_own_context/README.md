# Checking clause bodies in their own context

This compares `6f43a03c` with the
[clause-context change](../../../decisions/1351_clause_bodies_in_their_own_context.md).
Both binaries were built with the pinned OxCaml toolchain on macOS arm64.
The host load average stayed between 35 and 100 because other builds were
running, so retired instructions are the reliable measure here. Wall times
are listed only for completeness.

## Equal output

- Owned fixtures: every feature, conformance, upstream and check-outcome
  verdict is unchanged. Four HIR snapshots change. A catch-all body that the
  case tree copies into several leaves now shares one set of metavariables:
  `ex27`, `ex33` and `ex34` in chapter 49. In `ex18_stream_processors`, a
  metavariable argument names another slot that holds the same variable.
- Cubical `f92da774`, checked with `--include` of its root: 163 modules,
  including the 15 `--lossy-unification` modules that `main` accepts. All
  163 pass on both binaries, with byte-identical standard output and
  diagnostics. The other 180 `--lossy-unification` modules exhaust the
  checking budget on `main` and were left out. Total retired instructions
  were 5.885 × 10¹² before and 5.942 × 10¹² after (+0.98%).
- Standard library `Data.Nat.Properties` and `Function.Bundles` in one
  invocation: identical output, with 2,099 and 1,021 definitions.

## Work

Ten alternating pairs, `check --jobs 1`, with medians from
[the samples](samples.csv):

| Workload | Instructions before | Instructions after | Change | Peak memory before | Peak memory after |
| --- | ---: | ---: | ---: | ---: | ---: |
| `agda-oxide/semantics/core/unify.agda` | 535.2 M | 559.3 M | +4.5% | 21.2 MiB | 21.5 MiB |
| `agda-oxide/semantics/elab/warning_triggers.agda` | 262.1 M | 274.4 M | +4.7% | 13.7 MiB | 13.9 MiB |
| Standard-library pair | 3.852 G | 3.877 G | +0.65% | 90.3 MiB | 90.6 MiB |

Median wall times were 0.12 s and 0.125 s for `unify.agda`, 0.04 s for
`warning_triggers.agda` on both, and 1.045 s and 1.015 s for the
standard-library pair.

The first version checked every clause on its own and kept the
coverage-driven split choice (`precomputed_cover`). For a lone clause, that
choice tests whether every constructor of the split type is empty. It made
`warning_triggers.agda` 2.2 times as expensive (262.8 M to 578.9 M
instructions) and `unify.agda` 41% more expensive. The `Own_context` mode
now skips that choice. Only clauses that an earlier clause may refine are
checked first, together with the clauses before them. This gives
the figures above.
