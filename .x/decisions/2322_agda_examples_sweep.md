# 2322. Check Agda's own examples and skip disabled checks as Agda does

The owner browsed the `examples/` directory of the pinned Agda 2.8.0
checkout in an editor and met diagnostics on modules that Agda accepts,
such as `AIM4/bag/Bag.agda` (`unsupported: option --no-termination-check`).
Every `.agda` and `.lagda*` file under `examples/` was checked with pinned
Agda and with agx, from the include root that the module name implies and
with the extra roots of upstream's `examples/Makefile` where an import needs
them. The [sweep record](../bench/history/2026_12_16_agda_examples/README.md)
has the table and the remaining gaps.

## Decision

- Honour `--no-termination-check`. Agda 2.8.0 accepts it in an `OPTIONS`
  pragma without a warning, and its `termMutual` then does nothing: no
  termination check runs and the definitions unfold as if they had passed
  it. agx skips `Termination.check` for the completed group and for a
  tactic's generated function. Evaluation stays bounded by the step budget,
  so a definition that loops when unfolded ends the check as resource
  exhaustion, not as success.
- Honour `--no-positivity-check`. Agda's `checkStrictlyPositive` still
  computes occurrences and infers eta for recursive records but raises
  neither `NotStrictlyPositive` nor `RecursiveRecordNeedsInductivity`.
  agx keeps its occurrence analysis and eta inference and drops both errors.
- Both settings remain unsafe. `--safe` reports `SafeFlagPragma` before the
  check could be skipped, as before.

## Evidence

Pinned Agda accepted a module with `--no-termination-check` whose
`stuck (suc n) = stuck (suc n)` is not structurally recursive, with
`stuck zero ≡ zero` proved by `refl`, and rejected it after a later
`--termination-check`. It accepted `bad : (Bad → ℕ) → Bad` and
`record R : Set where field f : R` with `--no-positivity-check`. agx now
gives the same verdicts; the cases are in `definition_clauses_test.ml` and
`positivity_test.ml`, and the model is in `options.agda`. In the sweep,
23 modules that Agda accepts stopped failing on these options.

## Open questions

The `NO_POSITIVITY_CHECK` pragma and the `TERMINATING` pragma remain
separate work, as do the seven modules listed in the sweep record. The
examples are not yet a Dune inventory like `upstream_accepted.tsv`; their
include roots vary per directory, so a row needs its roots.
