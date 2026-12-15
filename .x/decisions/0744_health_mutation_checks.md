# Measure which split and relevance checks the tests can distinguish

Keep mutation results scoped to the implementation and selected tests.
Adding callers and adding assertions answer different questions. Measure
the effect of new cases by changing only the test file. Count a timeout
or a build failure separately from an assertion that detects a change.

## Index splitting

The [repository mutator](0108_mutation_testing.md) instruments a mirror
and requires a passing run with mutations disabled. Reproduce the
adjacent-suite measurement with the pinned OxCaml toolchain.

```
./x mutate agda-oxide/semantics/elab/indices.ml agda-oxide/semantics/elab/indices_test.ml
```

| Revision | Tests | Compiled | Killed | Survived | Timed out | Excluded |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `a64049b6` | Index | 226 | 115 | 111 | 0 | 0 |
| `a64049b6` | Index and clauses | 226 | 121 | 105 | 0 | 0 |
| `bcba8d49` | Index | 235 | 122 | 113 | 0 | 0 |
| `962860cd` | Index | 235 | 141 | 94 | 0 | 0 |

For the second row append `agda-oxide/semantics/elab/clauses_test.ml`.
The [indexed injectivity fix](0743_indexed_injectivity.md) changed the
site inventory between the two pairs. Only the last two rows isolate
the effect of the four additions to [the index suite](../../agda-oxide/semantics/elab/constraints/indices_test.ml).
They detect 19 more mutations, raising the share from 51.91% to 60.00%.

- A nested eta record can be empty because of a later field. Replacing
  that field by a natural number makes the absurd clause fail.
- Of `IsOne i0`, `IsOne i1`, `IsOne i` for a variable and an unrelated
  postulate `T i0`, only the first permits the absurd clause.
- Copying a cone must cover its contracting path. One endpoint comes
  from a recursive field and the other from a point constructor.
  Returning the field itself fails at the second endpoint.
- Matching a proof inside another proof can return a proposition's
  inhabitant. Returning a natural number instead fails the Prop split.

Agda 2.8.0 with `--no-libraries --double-check` agreed on all 11 sources
including the test prelude. Four passed. The seven failures comprised
four `ShouldBeEmpty`, one `CoverageIssue`, one `UnequalTerms` and one
`SplitInProp`. The native suite passed all 31 cases, as did the
instrumented suite with mutations disabled.

## Individual semantic changes

At `a64049b6` on Darwin arm64 with OxCaml `5.4.0+ox`, apply one edit at
a time in a separate checkout and rebuild in Dune's development profile.
Run the native `heads_test`, `elab_test`, `generalization_test`,
`expression_test`, `records_test` and `indices_test` executables in
[`semantics/elab`](../../agda-oxide/semantics/elab/README.md). Allow
180 seconds per build and 30 seconds per executable. Restore the
implementation after each edit.

| File | Edit applied in isolation | One detecting suite |
| --- | --- | --- |
| `heads.ml` | Omit the use-site `--irrelevant-projections` check | `elab_test` |
| | Omit the relevance check in `irrelevant_projection` | `elab_test` |
| | Omit the postfix projection's relevance check | `records_test` |
| | Ignore irrelevance on generalizable names | `generalization_test` |
| | Disallow projection inside an irrelevant definition | `elab_test` |
| | Remove the exception for local proof variables in Prop | `expression_test` |
| | Allow erased local variables at run time | `heads_test` |
| | Skip the field-specific check for a global projection | `expression_test` |
| `indices.ml` | Allow deletion of reflexive equations without K | `indices_test` |
| | Always use ordinary field equations under `--without-K` | `indices_test` |
| | Require deletion for equal natural literals | `indices_test` |
| | Ignore the conflict between distinct literals | `indices_test` |

All six suites passed before mutation and after restoration. All 12 edits
compiled and triggered test assertions. None survived or timed out.
These edits can overlap the automatic sites, so keep their totals separate.

The 94 surviving sites in the final automatic run need individual review.
For instance, changing the depth bound in nested record traversal could
affect resource use without changing the small examples. Which survivors
alter a reachable verdict or a resource limit remains open.
