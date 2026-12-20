# Preserve dependent pair arguments after matching indexed witnesses

The pinned Graded Type Theory Sigma/Weak module previously stopped at
the substitution on line 133. The release with this change checked
2,813 definitions in reference mode in 145.64 s (133.86 s user CPU,
2,808,004,608 bytes maximum RSS). Ordinary Agda 2.8.0 accepted the
file in 24.74 s with cached imports. Track the other evaluators
separately before counting the path.

The positive cases infer instance arguments and split both witnesses
in either order of constructor alternatives. Missing evidence, wrong
field types and holes fail as in Agda 2.8.0 with double checking.
Lint and 1,539 named native cases passed.

The [eight runs](controls.tsv) compare the 0426f3048 release with this
change on Equality's Function-universe. Both checked 1,495 definitions
using the reference evaluator, one job and compact diagnostics. Mean user
CPU increased from 3.1925 to 3.2000 s and maximum RSS increased from
276,955,136 to 277,495,808 bytes. Other jobs ran concurrently.
