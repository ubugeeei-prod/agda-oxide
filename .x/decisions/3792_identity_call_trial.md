# Measure the cost of retaining wide calls under identity

Keep the [sparse rule](3783_wide_pattern_calls.md) and reject its
unconditional extension to identity renamings. The trial took a
completed, unsealed call with five to 32 arguments in unique mode
and tried to retain its head before inspecting the reduct. All the
existing guards applied. Under an identity, variable lookup used
the current level bound directly. Each nested call shared the
8,192-node limit and the ordinary scope and occurrence checks.

The release candidate checked the previously counted SolutionSet
root in all four modes. The baseline exhausted its checking budget
at 96:66. This establishes a useful target for a narrower change.
It gives no new file credit. Pisano periods reached a later equation
and remained over budget.

Two alternating series reproduced a cost on Function-universe.
Retired instructions rose by 6.15% and 6.13% and peak RSS rose
by about 12 MB in each series. Substitution used 1.26% more
instructions in both. The extra work is consistent across the
series despite the varying load on the host.

Can we keep deferred calls and large projected arguments while
still reducing ordinary applications?

See the [control measurements](../bench/history/2026_12_23_identity_call_trial/README.md).
