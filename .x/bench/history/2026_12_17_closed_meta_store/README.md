# Checking for pending solutions during settlement

[Decision 2363](../../../decisions/2363_closed_meta_store.md) uses a
settlement-local survey before reading back large solutions. The pinned
release build on main at c741eaf55 (pin17m) and its candidate (ten17w)
checked original sources from Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` in fresh processes with
`ag2o check --jobs 1 --include . --diagnostics compact` and the default
100 million steps per module.

[Controls](controls.tsv) have identical output in ABBA order. On
Algebra.AbGroup.Base and Algebra.Group.GroupPath respectively, mean wall
time changed −11.28% and −7.95%, user CPU −3.71% and −0.45%, maximum
RSS −2.39% and +0.12%, retired instructions −0.50% and −0.12%.
Two samples per build on a shared host do not show a general speedup.

[TensorProduct](tensor.tsv) still exhausts its budget in both single runs.
The candidate used more wall time (33.43 to 36.98 s), CPU (30.65 to
31.86 user seconds) and peak RSS (1.72 to 2.41 GB). Diagnostic runs
before the change repeatedly visited solution readback in settlement.
A separate probe that surveyed the late store instead reached component
discovery for termination, which also expands large solutions. That
probe supplies no acceptance evidence. Coverage is unchanged.
