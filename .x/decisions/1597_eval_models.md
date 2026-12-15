# 1597. Separate the evaluator's specification models

The 4,192-line proof was eighth in the source size ranking at 2ee82f2b4.
Keep `eval.agda` as the public import point. It now explicitly re-exports
the names from 15 focused proof modules. Shared bounds and equality facts
live in `eval_bounds`. Face, clause and interval laws can be checked separately
from the later transport and composition models. Install the siblings beside
the entry module. The largest sibling has 500 physical lines.

Every original line from 20 through 4192 was assigned once, retaining each
declaration body and its comments. An external consumer imported all 115
entries listed by the facade and used the addition law. Both Agda 2.8.0
and Ag2O checked it. Clean upstream checking used `--safe --without-K`
and `--double-check`. In reference, cached, projection and native modes
the original module had 1,196 definitions. The 16 files together have
the same 1,196 definitions, including zero local definitions in the facade.
Dune lint, scoped formatting and byte comparison of the 16 installed
sources passed.

These are specification proofs. Splitting evaluator implementation code,
testing evaluation results and measuring hot paths remain separate work.
