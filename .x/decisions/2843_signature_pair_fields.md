# Keep expanded fields with the signature that owns the pair

Checking the pattern argument of `elim` in Equality's
`Simple.from-isomorphism-is-equality` expands an earlier implicit
pair. Its fields are allocated during the helper but inherit the
pair's birth. The helper was demanding the fields before conversion
had reached the equality proof.

Apply the nested declaration rule to inherited holes whose birth
lies in the current signature before the helper. Preserve the
outer obligations until the enclosing check. Move the range check
beside the unsolved argument diagnostic in Metas_checks.

Pinned Agda 2.8.0 with double checking and the release checker
agree on the inferred pair, an invalid proof and an ignored pair
that remains unconstrained. All four modes check Simple. The
separate structure identity example still depends on a failing
Category declaration at line 1487, reproduced before this edit.
Both controls have higher mean CPU and peak memory under concurrent
load with similar instruction counts.

See the [control measurements](../bench/history/2026_12_20_signature_pair_fields/README.md).
