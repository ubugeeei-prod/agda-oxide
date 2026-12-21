# Retain checked calls when pruning rigid map inputs

The [ABBA controls](controls.tsv) compare release `3929e7f77`
(`tt335n`) and the change on that commit (`tt340n`). Both used
one job, the reference evaluator, default limits, compact diagnostics
and `OCAMLRUNPARAM=o=25` on the pinned compiler.

Both checked the same 789 definitions in
`DomainTheory.BasesAndContinuity.Bases`. Mean user time fell
from 2.800 to 2.785 s and peak RSS fell by 1,589,248 bytes.
Mean retired instructions rose by 0.005%. The three small
transport controls preserved the results and peak RSS.
The wrong first component cost 0.07% more instructions.

## Compact basis

The reference run of `tt335n` on the pinned `CompactBasis.lagda`
was stopped by the external memory monitor at 4,134,912,000 bytes
peak RSS after 70.16 s elapsed. It used `OCAMLRUNPARAM=o=10`
and included one sampling interval. A stack sample found
`Unify_metavariables.prune` expanding a rigid application
through quotation of its arguments.

With `tt340n` and the control settings above, the reference
run completed in 3.83 s at 184,172,544 bytes peak RSS. All four
modes checked 500 definitions. These measurements distinguish
completion from an interrupted run with different GC settings.
Agda 2.8.0 also accepted the pinned source. The dependent
`ScottLocalesOfScottDomains` still reached the step bound.

Lint, 2,505 native cases and 30 module system HIR comparisons passed.
