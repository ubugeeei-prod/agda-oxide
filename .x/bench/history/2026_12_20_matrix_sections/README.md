# Check unambiguous trailing constructor sections immediately

The [constructor change](../../../decisions/2820_matrix_sections.md) restores all 229 definitions of
Cubical.Algebra.Matrix on f92da774. Each of the [four checks](integration.tsv)
used a fresh release process, one job, compact diagnostics and the
default budgets. Agda 2.8.0 accepted the [identical file](sources.sha256)
with `--no-default-libraries -i .`. Matrix was already in the ledger.

The [ABBA ABBA control](controls.tsv) checked 100 definitions of
Cubical.Algebra.Group.QuotientGroup in reference mode. Mean user time
changed from 1.5725 s on ac2c8d7c2 to 1.5525 s and maximum RSS from
188,497,920 to 188,006,400 bytes under concurrent load.
