# Bound the scan of completed instance solutions

At `5c825864a` the reference evaluator exhausted the default checking
budget for Definition/Conversion/FullReduction.agda. A release based on
`7ad0bb3ee` with this change checks the original 175 definitions in
[all four modes](integration.tsv), using default limits, compact
diagnostics and one job. The path already had a historical success.
This recovery does not increase the cumulative count.

The first trial used the same short probe for ordinary and lossy
instances. It [restored FullReduction](trial_integration.tsv) but
made early fallback expensive. On the Agda Unimath addition isometry
we stopped this trial above 7 GB during quotation. The original release
checked 10 definitions at 2,510,241,792 bytes peak RSS and 60.49 s user
CPU. The final release checked the same 10 at 2,480,062,464 bytes and
63.55 s user CPU. The ordinary instance scan now retains the original
clause charges and application sharing up to its existing transition
to dense charging.

In [ABBA controls](controls.tsv) A is the release at `7ad0bb3ee` and
B adds this change. Definition/Typed/EqRelInstance.agda returned one
definition each time, with mean user CPU 1.165 and 1.09 s respectively.
The 16-level instance tree in the termination group test returned 13
definitions for the decreasing argument and rejected the nondecreasing
one, matching Agda 2.8.0 with double checking. Mean instructions
increased from 821 to 831 million for acceptance and 944 to 973
million for rejection. The [earlier trial](trial_controls.tsv) increased
them to 1,005 and 1,462 million respectively on the same inputs.

The lint audit and 1,450 release cases passed. The direct kernel test
places a large unused capture before a recursive reference and requires
the reference to survive fallback within 70,000 steps.
