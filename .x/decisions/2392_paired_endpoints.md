# Retry both endpoints when a later argument determines the line

In Cubical.Homotopy.EilenbergMacLane.Properties the family argument of
flipTransport is implicit. The retained transport calls compare the two
types at the ends of the line before the line itself. This postpones
`?A i0` and `?A i1`. The [single-equation retry](2360_retained_call_trials.md)
stops before comparing the line that would determine both.

A diagnostic trial that permitted arbitrary pairs ran out of steps
in the imported TensorProduct proof. Restrict extra work to a lossy
call trial with exactly two new, unguarded, direct equations in the
same context and inversion depth. Require a common flexible head at
opposite visible endpoints. Replay the two original equations in
order inside the same trial. Its existing snapshot owns rollback,
image checking and the requirement to leave no new pending equations.
No choice of a default family is involved.

The [queue model](../../agda-oxide/semantics/core/unify/unify_trials.agda)
tracks the eligible pair and the effect of a third delay. It assumes
classification of equations. The executable tests cover that classification
and inference. Six positive and five negative probes agree between
Agda 2.8.0 and all four modes. Removing the lossy option still leaves
the family unsolved, and writing the family explicitly succeeds.
See the [samples and budget boundary](../bench/history/2026_12_17_paired_endpoints/README.md).
