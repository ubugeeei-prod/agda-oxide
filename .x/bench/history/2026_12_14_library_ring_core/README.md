# Two additional standard-library-meta roots

Combine the [previous 2,825 files](../2026_12_14_library_named_continuation/current.txt)
with [two additions](additions.tsv) for an [inventory](current.txt)
of at least 2,827 of 9,424 files across 47 projects (30.00% rounded).
The standard-library-meta count rises from 41 to 43 of 75.

The [17 probes](probes.tsv) cover uncounted ring solver and derivation
roots. Check each separately with `ag2o check --jobs 1 --diagnostics compact`,
adding one `--include` per [manifest](../../../fixtures/manifest.json)
include directory in order before the path. The survey ran at most
three checks at once with default checking limits. The binary SHA-256 was
`a38d3680cec49b60861b94f86fc1c4000339a53f80e6858ee73febc471d88f60`.

After the [clause fix](../2026_12_14_pattern_lambda_clauses/README.md),
`Ring.Core` passed with 106 definitions. `Derive.TestTypes` passed with 72.
The sequential replay at 6737bd97 matched both counts with binary SHA-256
`368de5b9dcb981e766e0573e6df0293812cabe3724911f122f8a7dca547c678e`.

Eight checks still stop on a withheld reflection in the ring tactic
after [commitTC](../../../decisions/1222_reflection_commit.md), six on
pattern matching in `ClauseBuilder` and one on instance resolution for
`Semigroup`. All fifteen remain outside the inventory.
