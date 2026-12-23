# Check the metric-spaces index in agda-unimath

The index imports the [metric quotients](3753_unimath_metric_quotients.md)
module. Check it as a separate root because success on one import
does not establish that the complete import graph checks together.
The same release candidate checked this index with zero local
definitions in reference, cached, native and projection modes at
default budgets.

On the combined commit `fddf8cc4a`, both the quotient module and
the index also passed a fresh reference check. The index took
119.22 seconds (70.94 seconds of user CPU, 1,140,703,232 bytes
peak RSS). The workspace check passed 584 safe specifications and
10,143 native tests.

Agda 2.8.0 independently checked the index in the pinned export
with existing dependency interfaces and `+RTS -M4G -RTS`. It exited
0 in 48.02 seconds with 31.86 seconds of user CPU and peak RSS of
2,181,873,664 bytes. The group-theory index remains separate until
its abelianization import checks within budget.

See the [replay and cumulative inventory](../bench/history/2026_12_23_unimath_metric_spaces_index/README.md).
