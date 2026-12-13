# Keep read-only and solving comparisons separate

The [stage 6 experiment](1004_woset_solution_demand.md) exposes
a repeated conversion inside Iso.sec of isWeaklyExtensional≺.
The [measurement](../bench/history/2026_12_13_woset_spines/README.md)
supports testing reuse of expensive completed comparisons within
one equation. Keep it in a disposable build. It depends on
experimental earlier assignments and the ordinary checker is
still constructing the first implicit type on line 694.

## Why the mode matters

The first expensive read succeeds after 26,710,805 steps. The
solving walk of the same arguments spends another 284,464,267,
mostly inside more reads. None of the completed same_spine calls
in the first billion steps returned a mismatch. Nevertheless the
solving walk reached erased evidence three times on each of the
first three visits. Discarding it on read success could lose
assignments. A read result cannot discharge a solving obligation.

In the diagnostic, reusing only read value pairs leaves almost a
billion exclusive steps in solving walks. Reusing successful
comparisons separately by mode while excluding observed solver
effects lets the conversion return in 51,871,157 steps. Keeping
only results costing at least 128 steps reduces this to 26,052,392.
That threshold increases the first replay cost with read reuse
alone. Measure both phases and replacement together.

## Conditions for a checker experiment

The Dependent JIT Language Specification v0.1 §§6.4, 9.4, 14.7
and 22.2 motivate the following constraints.

* Keep the dependent comparison order. Establish the current type,
  scope, binder level, visibility, reduction rules and comparison
  mode. Same operands and a count of solutions cannot certify a
  typed judgment. Preserve the original equation on postponement.
* Separate proof dependencies, retry triggers and the validity of
  stored results. Scope reuse to one equation. Invalidate on a
  relevant assignment, fresh meta, rollback, rewrite or context
  change, including restoration to the same counters.
* First test a small, explicitly pure subset. Make a successful
  child report whether it touched erased evidence, mutable solver
  state or an unknown operation. Propagate uncertainty to its caller.
  Fall back to ordinary comparison when the contract cannot be
  established. Never store partial work, failures or exhaustion.
* Record the maximum extra depth required by a successful subtree
  and check available headroom before reuse across different call
  depths. Test near the depth and fuel limits and at cancellation
  points. Bound retention of reachable graphs as well as entry
  counts. Include the cost of computing the key and validating it.

## Open questions

Can the pure subset cover the heavy arguments of equivImplicitΠCod-fst
and isom-fun while preserving all evidence effects under ua? Compare
against the uncached path on small examples with a real irrelevant
goal, a failed assignment, local mismatch, retry and rollback. Check
the returned judgments and store contents, including pending equations.
Repeat in the native, cached and reference modes. Measure both
directions of the isomorphism and the whole file after validating
the earlier compact solutions. The current observer cannot establish
a whole-checker speedup.
