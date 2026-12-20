# 2972. Track shared constructor indices in speculative unification

A compatibility test can unify two copies of a constructor pattern
containing fresh unknowns and then roll back. Keep the actual
obligations created by this comparison. Require the same saturated
datatype, direct fresh arguments, a solved common type, identical
normal forms and no postponed equation. Restrict the evidence to the
exact marked obligations of a successful caught trial that requests
rollback. Require full settlement when committing the trial.

Test a conflicting index, an unknown compared with another unknown,
an unrelated pending obligation and a committed hole. Can checking
also preserve the original datatype under section parameters? See the
[measurements](../bench/history/2026_12_21_speculative_indices/README.md).
