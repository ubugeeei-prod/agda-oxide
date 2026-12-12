# Package coverage at bc3dd2dc

The [combined run](results.json) accepted 1,396 of 2,381 modules on
Darwin arm64 at `bc3dd2dc3e7d5946349b83cb4178b2f7f99b321b`.
Each source starts a fresh development checker with its imports,
a 30-second timeout and a 65,536-byte limit per stream. The upstream
comparison and native test coverage ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 3ba9b5af | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,149 / 1,187 | [+2](compare_standard_library.json) | 38 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

The [previous run](../2026_12_13_package_coverage_3ba9b5af/README.md)
accepted 1,147 standard library modules. [Inferring a shared parameter
type](../../../decisions/0933_datatype_parameter_holes.md) lets
Relation.Binary.Reasoning.MultiSetoid and Algebra.Module.Morphism.ModuleHomomorphism
check 47 and 420 definitions. Both roots produced identical output in
all four evaluation modes. Three standard library modules passed with
warnings. No previous success was lost. In Cubical v0.9, 745 roots
still stop at the [square endpoint](../../../decisions/0705_square_endpoint_oracle.md).

## Source checks against Agda 2.8.0

Agda previously checked all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda accepted the 144 successes in [cubical.json](cubical.json).
Use the [importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the module name Accepted49. The importer SHA-256 was
`f756350fa46059bf006f49e0dc2cc1fc3759aa3985cd8a86bed2d5576ae7f610`.
These comparisons establish source acceptance under the library flags.
Equivalence of elaborated terms remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with six workers. Both
runs used the same executable SHA-256. The isolated manifest and gitlink
change explains `working_tree: true` in [the report](upstream/results.json).

| Comparison on the same files | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 174 | 0 |
| [3ba9b5af](upstream/compare_after.json) | 242 | 43 | 0 |

Of [1,257 roots](upstream/cubical.json), 285 passed, 971 were rejected
and one was incomplete. Agda accepted all 285 imports. The Accepted49
importer SHA-256 was
`c84f2719ce79052098e7a87503eb891746fb5c161a5a3e897f9be15cb1d0636c`.
Checking all 43 additions together with two workers produced identical
output in reference, native, cached and projection modes.

Forty additions belong to Relation.Binary.Order, including Poset, Proset
and Woset. The other three are Algebra.Semigroup, Algebra.Semigroup.Base
and Displayed.Record.

At df2a90c6, [quoting named macro operands](../../../decisions/0932_macro_operands.md)
let Displayed.Record check 82 definitions and brought the count to 243.
The [Agda proof](../../../decisions/0934_forwarded_operand_positions.md)
models the correspondence between argument positions and bound values.
At 2575390b, Algebra.Semigroup.Base still stopped inside `catchTC`.
[Meeting reciprocal level bounds](../../../decisions/0937_applied_level_bounds.md)
lets that file check 81 definitions without changing the trial's rule
for pending constraints.

### Incomplete check

Relation.Binary.Order.Woset.Simulation previously stopped in Displayed.Record.
Agda 2.8.0 accepts the file. A diagnostic build identified step exhaustion
at the default limit of 100,000,000. A separate run with
`--max-steps 200000000` also exited with a resource error. The report
retains the default limit and counts this root as incomplete.

### The next record macro

592 roots first stop at [Algebra.Monoid.Base line 116](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Algebra/Monoid/Base.agda#L116).
Agda accepts the original file. In a diagnostic build, agx still
needed evidence of `isEquiv` for the first projection of the supplied
equivalence. No equations were pending at the check for unsolved
metavariables.

For a smaller comparison, copy the first 126 lines through MonoidPath
to a new module, changing its module name to match the filename.
Keep the library flags and vary only the second operand of
`𝒮ᴰ-Record`. All four agx modes agreed on these probes.

| Second operand | Agda 2.8.0 | agx |
| --- | --- | --- |
| `IsMonoidEquiv` | Accepted | Unsolved implicit argument |
| `(λ M e N → IsMonoidEquiv M e N)` | Accepted | Accepted |
| `(λ M e N → IsMonoidHom M (e .fst) N)` | Unsolved constraints | Accepted |

The last row is an open disagreement. The successful agx check alone
cannot establish that the inferred terms match Agda's. The probes and
diagnostic build are excluded from the package results.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49007976864)
ran 4,655 named tests. All four agx evaluators checked the 138 safe
specifications with identical output. The [instrumented run](coverage.json)
covered 37,449 of 38,849 lines and 19,106 of 21,061 branch outcomes
in 114 implementations with zero skipped points.
The [quotation tests](../../../decisions/0935_quoted_operand_indices.md)
detected 24 of 30 focused mutations at 3e7e3441 before the operand changes.
