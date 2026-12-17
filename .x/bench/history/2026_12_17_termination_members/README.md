# Termination under solved arguments

[Decision 2365](../../../decisions/2365_termination_members.md) compares
`pair18p` (db4653483) with `visit18a` and its byte-identical rebuild
`visit18b` on the pinned OxCaml release profile. All commands ran with
one checker job on a shared Apple silicon host. Wall times include other
builds competing for CPU.

Take an archive of Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f
including its library file. Keep lines 1–305 of
`Cubical/ZCohomology/Groups/Torus.agda` and lines 1–477 of
`Cubical/Algebra/AbGroup/TensorProduct.agda` at their original paths.
Check each with `/usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact PATH`
using the default reference evaluator and default step budget.

| Prefix | Before | After | Peak RSS before → after (GB) |
| --- | --- | --- | --- |
| Torus | [steps exhausted](ZCohomology.Groups.Torus.pair18p.txt) | [39 definitions](ZCohomology.Groups.Torus.visit18b.txt) | 1.83 → 1.07 |
| TensorProduct | [steps exhausted](Algebra.AbGroup.TensorProduct.pair18p.txt) | [124 definitions](Algebra.AbGroup.TensorProduct.visit18b.txt) | 2.42 → 1.26 |

These single samples measure different outcomes. Neither prefix counts
toward coverage. Instrumented checks of the full roots still exhaust
steps later, in the computation of `1=0` and the proof of `⨂assocIso`.

[Complete controls](controls.tsv) alternate baseline, change, change,
baseline with identical standard output on each root. Mean retired
instructions fell 1.51% on HITs/Torus/Base and 1.68% on HITs/Susp/Properties.
Mean user CPU changed by −3.31% and +0.38% respectively, and mean maximum
RSS by −6.51% and +0.57%. Two samples per build cannot establish a
general speedup.
