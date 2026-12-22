# Check closed record domains before opening dependent families

After the two section levels settle in ordinal exponentiation,
`VII` splits a dependent pair. Opening the family to decide whether
the split should wait can instantiate the same closed proof at every
use. The reference check ran out of steps in this read.

Keep the level lookahead. In lossy inference with an empty equation
queue, try the existing bounded dependency check on the record domain
before evaluating the family. It checks captures, local definitions and
solutions, and validates older assignments. Restrict it to two through
eight eliminations on a known record. Exclude opaque blocks, paths,
endpoint and line reads, solution trials, capture and rewriting.
An unknown dependency falls back to ordinary readback. No conclusion
is cached across assignments. The clauses and their types still need
the same checks.

In all four evaluators a family with 48 nested calls to a checked
identity takes 2 steps to inspect and 144 to read back. A chain of
bare lambdas did not distinguish the two paths. Tests include an open
capture, an open body, retraction, trial state, ordinary inference,
an opaque block and an oversized spine.

The pinned reference check of `Ordinals/Exponentiation/Taboos.lagda`
with `OCAMLRUNPARAM=o=25` now checks 670 definitions within the
default limits. The previous build exhausted the step budget.
The change in outcome prevents an equal-output timing comparison
on that input.

See the [control measurements](../bench/history/2026_12_22_closed_record_domains/README.md).
