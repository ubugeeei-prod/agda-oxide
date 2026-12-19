# Transport through nested copattern projections

The [nested projection change](../../../decisions/2774_copattern_transport.md) clears the endpoint mismatch
at Cat.Univalent line 63. The check still reports an unresolved
argument at line 52. No coverage change.

[Release reference runs](controls.tsv) compare 3cedcf27b (A)
and this change (B) on Structures.FinSet with the pinned Mini
export, one job, compact diagnostics and default limits. All eight
processes checked 74 definitions. Mean user time increased from
5.503 to 5.800 seconds and maximum peak RSS from 417,366,016 to
417,939,456 bytes. The retired instruction counts ranged from
55.217 to 55.237 billion across both builds. The package replay
ran concurrently. This is a correctness change with a measured
time regression on the control.

Native tests passed including 202 evaluator, 359 unification
and 152 elaboration cases.
