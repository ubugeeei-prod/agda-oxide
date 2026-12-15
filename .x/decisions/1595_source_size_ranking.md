# 1595. Rank and limit handwritten source files

The owner set a maximum of 666 physical lines for implementations, tests,
proofs and examples. This includes build and workflow code. Skip generated
output, external fixtures, data and documentation. Count LF boundaries and
one last line for nonempty unterminated input. Sort by decreasing length
with paths as the stable tie breaker. Report every violation in one run.

The strict `verify lines` report on 22ebfd06c found 100 violations. The five
largest were unify_test.ml (9,616), eval.ml (8,234), unify.ml (7,576),
eval_test.ml (5,883) and wasm_emit.ml (4,509). Tackle the largest first.
During the migration, check and CI use a temporary per-path ceiling for
the remaining files. Each split removes its rows. Delete the ceiling
mechanism once the strict report passes. The strict report ignores the
table throughout.

Scoped verification included the six workspace audit cases, six command
cases and 31 verifier cases. The fixtures cover CRLF, Unicode, final partial
lines, 666 versus 667, growth, path selection, ranking and ties. The live
report took 0.30 s on 8e1fe17e6. The scanner uses the verifier's inventory
plus repository entrypoints, workflows and authored fixture harnesses.
Extend its source suffixes when introducing a new implementation language.
