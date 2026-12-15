# Scope, Graded Type Theory and stdlib-classes

The [previous 3,419](../2026_12_15_scope_prelude/README.md), these
[five additional paths](additions.txt), and the [seven stdlib-classes
paths](../2026_12_15_anonymous_instance_sections/additions.txt) give a
cumulative **3,431 of 9,424** across 47 projects. Taking the sorted union
in the C locale yields 3,431 distinct paths, all in the pinned manifest.
The [class checks](../2026_12_15_anonymous_instance_sections/README.md)
bring stdlib-classes to 74 of 98.

| Package | Module | Definitions |
| --- | --- | ---: |
| Scope | Scope.Split | 78 |
| Scope | Scope.Sub | 25 |
| Graded Type Theory | Definition.Typed.EqRelInstance | 1,156 |
| Graded Type Theory | Graded.Derived.Identity | 1,192 |
| Graded Type Theory | Graded.Usage.Restrictions.Satisfied | 1,356 |

The [dot-pattern change](../../../decisions/1961_erased_dot_patterns.md)
at ac12a548d brings Scope e12c62a9 to 8 of 14. Both roots pass ordinary
Agda 2.8.0 with package settings and all four evaluator modes. The
[additional upstream double-check limitation](../../../decisions/1941_erased_candidate_arguments.md)
still applies.

Graded Type Theory fbe73619 reaches 263 of 472 using standard library
2a5a0dec. Agda 2.8.0 checked all three in clean exports using
`--library-file=LIST --no-default-libraries` with the two packages'
library descriptors. All three passed individual checks at 072f8a16b.
Their first enabling change is unknown.

At 64dd4cdd9 run `ag2o check --jobs 1 --diagnostics compact --eval-mode MODE
--include GTT --include STDLIB/src FILE`. Reference, cached, projection
and native all accepted the first two roots when given together. Appending
Satisfied to that invocation exhausted the shared budget on that last
root in every mode. Satisfied passed in its own process in all four modes
with the default budget. The count measures individual roots.
