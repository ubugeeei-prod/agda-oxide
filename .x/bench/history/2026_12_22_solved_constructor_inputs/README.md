# Keep solved inputs covered by a constructor field

The [ABBA runs](controls.tsv) compare `aafb71ac4` (`gt356n`)
with this change on `d8550d696` (`tt361n`). Both used the
release profile, one job, reference evaluation, compact diagnostics,
default checker limits and `OCAMLRUNPARAM=o=25`. The controls use
a tree grown to depth eleven with an inferred, explicit or missing
input. All paired outputs agree, including rejection of the missing
input. Each small control took 0.01 s of user time. Their peak
RSS increased by 16,384 to 32,768 bytes. Mean retired instructions
rose 0.12% on the inferred input.

TypeTopology's `Bases` checked 789 definitions. Mean user time
rose from 2.775 to 2.785 s. Peak RSS fell from 185,024,512 to
183,861,248 bytes. Lint, 2,510 native cases and 30 module system
HIR comparisons passed.

For `C-Spaces.UsingNotNotFunExt.ComputationExperiments`, a sample
at `97b1cf32a` showed quotation during neutral argument pruning in
`PLUS-interpretation`. The new sample reached termination checking
instead. The external memory monitor stopped both checks. The peaks
were 2,660,286,464 and 3,425,484,800 bytes respectively, including
monitor overshoot. Neither is a completed measurement. No path is
added here.
