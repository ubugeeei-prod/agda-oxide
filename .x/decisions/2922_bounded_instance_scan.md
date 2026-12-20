# 2922. Bound the inspection of solved arguments in retained calls

Expanding every solved argument revisits a large ordinal proof.
An unbounded walk of retained environments instead exhausted the
step budget in an Agda Unimath pushout. Use the existing bounded
reachability probe for retained calls under the ordinary instance
guards. Only a complete negative scan can skip instantiation.
An open solution, a possible call or exhaustion of the probe uses
ordinary instantiation. Always walk the original instance witnesses.

The regression from decision 2918 checks decreasing and nondecreasing
mutual recursion through solved arguments in both inference modes.
The focused suites passed 863 cases. All four modes checked both
the ordinal proof and the earlier pushout. Can the next pending
level in Ordinals.AdditionProperties be determined from its endpoints? See the
[measurements](../bench/history/2026_12_21_bounded_instance_scan/README.md).
