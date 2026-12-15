# Keep both family calls during lossy type comparison

A family can compute to a projection at zero and to a constant at
successor. Given `pt : {n : Nat} {p : P} → F p n` at an expected type
`F p zero`, reducing that expectation loses the name of the family
and the index. Reducing both sides also hides the common call when
the expected index is a variable. The same loss happens under a
constructor in `Cubical.Homotopy.EilenbergMacLane.Base`.

Preserve the original call when checking a term application and
when comparing its result, only under `--lossy-unification`. Keep
using the reduced type to expose hidden binders, select constructors
and check records. The [existing trial](1149_lossy_path_pruning.md)
compares the arguments of calls with the same head and checks their
images before committing. This keeps assignment and rollback in one
place. No new inverse rule is needed for blocked or reduced heads.

The [regressions](../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
include both computed indices and a family nested inside a constructor.
A different family, a wrong index and missing inference permission
must still fail. Projecting the result of a blocked call is open.
See the [library replay and measurements](../bench/history/2026_12_14_blocked_calls/README.md).
