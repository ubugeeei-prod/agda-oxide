# agda-oxide (agx)

![agda-oxide, an Agda toolchain in OxCaml, with an engraving of Euclid](.x/assets/readme_hero.jpg)

An Agda toolchain in OxCaml: checking, formatting, linting, a language server,
and native compilation, built on one lossless syntax tree and shared in-memory
state. Agda specifications of the implementation sit beside the code.

[Open the Playground](https://ubugeeei-prod.github.io/agda-oxide/playground/)

The goal is checking that feels immediate without weakening Agda's guarantees.
Compatibility with real Agda packages comes first. Optimization is measured.

## Status

`agx check` covers a substantial core of Agda:
- implicit arguments and universe polymorphism
- indexed families and dependent pattern matching
- `with` and `rewrite`
- records with eta
- modules and imports
- generalization
- instance search
- positivity, coverage, and termination checking

`agx check --safe` applies Agda's safe-mode rules to every module checked in
the invocation, including imports.

The checker also supports parts of cubical Agda, reflection, sized types,
coinduction, `Prop`, rewriting, and erasure. The
[feature matrix](.x/fixtures/owned/features/README.md) records the cases that
agree with pinned Agda. The [roadmap](agda-oxide/roadmap.md) tracks remaining
language support and proof obligations.

`agx run` evaluates checked Boolean and natural-number entries and specializes
unary Boolean entries with `--arg`. A separate [JIT experiment](agda-oxide/jit/README.md)
generates code for Boolean type families during checking. The
[AOT compiler](agda-oxide/aot/README.md) builds the closed scalar subset with
Cranelift. A [browser playground](apps/wasm_editor/README.md) runs the
language server in WebAssembly.

## Measured progress

### Language coverage

<!-- feature-matrix:start -->
The [feature suite](.x/fixtures/owned/features/README.md) agrees with Agda 2.8.0
on **981 / 1067 cases (91.94%)** across 50 chapters.
agx accepts 554 of 606 positive cases and rejects 427 of 461 negative cases.
There are 84 unsupported cases, 0 exhausted, 2 other mismatches,
0 known wrong acceptances and 0 unrecorded cases.
<!-- feature-matrix:end -->

The [upstream regression suite](.x/decisions/0794_index_domains_and_forcing.md#checks)
also passed all 216 selected successes and 388 selected rejections.

### Pinned package coverage

At [`911a0918`](.x/bench/history/2026_12_13_remainder/README.md#pinned-packages), `agx check` accepted
**1,461 of 2,381 modules**. All checks finished. No previous success was lost.
Each check starts with a pinned source file and includes its imports.

| Package | Accepted | Coverage | Cumulative gain | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Agda standard library v2.4](.x/bench/history/2026_12_13_package_coverage_014ef8eb/cumulative_standard_library.json) | 1,187 / 1,187 | 100% | +101 | 0 | 0 |
| [Cubical v0.9](.x/bench/history/2026_12_13_package_coverage_014ef8eb/cumulative_cubical.json) | 171 / 1,091 | 15.67% | +63 | 920 | 0 |
| [agda2hs v1.4 libraries](.x/bench/history/2026_12_13_package_coverage_014ef8eb/cumulative_agda2hs.json) | 103 / 103 | 100% | +5 | 0 | 0 |

[Agda 2.8.0](.x/bench/history/2026_12_13_package_coverage_b15d08d6/README.md#source-checks-against-agda-280)
accepted all 1,187 standard library modules, the 171 Cubical successes
and all 103 agda2hs modules.
At `41063155`, all four evaluators [checked the entire standard library](.x/bench/history/2026_12_13_two_sphere/README.md#whole-list-replays-at-41063155)
with identical output and warnings. The [two-sphere checks](.x/bench/history/2026_12_13_two_sphere/README.md) also matched across all four modes on 171 Cubical modules and 103 agda2hs modules,
including `Categories.Instances.Discrete`, `Modalities.Lex` and `Foundations.HLevels.Extend`.
Agda's separate internal check
[still stops in some imports](.x/bench/history/2026_12_13_package_coverage_b15d08d6/README.md#source-checks-against-agda-280).

In Cubical v0.9, 747 [remaining rejections](agda-oxide/roadmap.md#where-the-standard-library-fixture-stands)
first reach the [same square endpoint](.x/decisions/0705_square_endpoint_oracle.md).
The remaining 173 encounter `--lossy-unification`.
In a [copy of v0.9 with only the endpoint corrected](.x/bench/history/2026_12_13_package_coverage_14b8bc83/README.md#cubical-diagnostics),
Agda and agx now check all nine selected modules. On a [larger, overlapping sample](.x/bench/history/2026_12_13_generated_swaps/README.md#direct-importers),
agx improved from 8 to 10 of 33.
In a [separate copy without the option](.x/bench/history/2026_12_13_package_coverage_37d1d3c3/README.md#where-the-option-refusals-lead),
172 of those 173 reached the same square endpoint.

On **upstream Cubical `f92da774`**, which includes the endpoint fix,
[agx and Agda 2.8.0 checked at least 512 / 1,257 modules (40.73%)](.x/bench/history/2026_12_13_two_sphere/README.md).
That includes all [349 earlier successes](.x/bench/history/2026_12_13_package_coverage_14b8bc83/README.md#cubical-diagnostics)
and 163 more, including `Tactics.NatSolver.Examples`, `Axiom.Omniscience`,
`HITs.Nullification.Properties`, `HITs.Localization.Properties`, `Data.Nat.Mod`,
`Data.Nat.BinarySearch`, `HITs.FiniteMultiset.Properties`,
`HITs.FreeComMonoids.Properties`, `Data.Fin.Properties`,
`Data.Int.Properties`, `Data.Rationals.Base`, `HITs.S1`, `HITs.S2`,
`HITs.S2.Properties`, `HITs.Susp.Base`,
`HITs.Susp.LoopAdjunction`, `HITs.Susp.Properties`, `HITs.Susp`,
`HITs.Join`, `HITs.Join.Properties`, `Codata.Conat.Bounded`,
`HITs.Pushout.Flattening`, `HITs.Pushout.Properties`,
`HITs.Pushout.KrausVonRaumer`, `HITs.Cylinder.Base`,
`HITs.MappingCones.Properties`, `HITs.DunceCap`,
`HITs.Truncation.FromNegTwo.Properties`, `HITs.Truncation.Properties`,
`Axiom.Choice`, `Algebra.CommSemiring.Instances.UpperNat`,
`Structures.Record`, `Homotopy.Loopspace`, `ZCohomology.Base` and `HITs.Wedge.Base`.
The [last full run](.x/bench/history/2026_12_13_package_coverage_014ef8eb/README.md#upstream-cubical)
improved from **323 to 373** with no lost successes. It recorded 347
rejections, 527 resource limits and 10 timeouts. Later checks
confirmed those 373 plus 139 additions.
[Individual checks](.x/bench/history/2026_12_13_abgroup_readback/README.md#independent-checks)
of `Algebra.AbGroup.Base`, `Instances.DirectProduct` and `Instances.Hom`
finished in 28.25, 28.02 and 28.57 seconds respectively. Concurrent
checks can still exceed the 30-second deadline.
These results stay outside the pinned total.

Cumulative gains use `c4bb382e` for the standard library and Cubical and
`f1c96972` for agda2hs. The [last five-package run](.x/bench/history/2026_12_12_fixture_compatibility_c4bb382e/README.md)
at `c4bb382e` accepted 1,717 of 2,919 modules with 57 incomplete checks.

In a [separate run at `f61b41cb`](.x/bench/history/2026_12_13_category_indices/README.md),
agda-categories improved from **436 to 442 of 502** under a 30-second deadline.
Of 52 incomplete checks, 17 reached the checker limit and 35 timed out.
[Longer retries](.x/bench/history/2026_12_13_category_indices/README.md#deadline-retries)
confirmed 11 further successes, bringing the distinct total to **453 of 502**.
[Agda 2.8.0 checked all 502](.x/bench/history/2026_12_13_category_and_primitive_checks/README.md#upstream-source-check)
with the same standard library.

Agda primitive sources stayed at **10 of 36**.
[All 36 import clients](.x/bench/history/2026_12_13_category_and_primitive_checks/README.md#primitive-files-and-imports)
passed with both Agda and agx.

Recheck the two largest packages with
`./x corpus --fixture standard_library --fixture cubical`.

### Native test coverage

The [instrumented run at `014ef8eb`](.x/bench/history/2026_12_13_package_coverage_014ef8eb/coverage.json)
covered 114 implementations with zero skipped instrumentation points.

| Metric | Reached | Coverage |
| --- | ---: | ---: |
| Lines | 38,765 / 40,194 | 96.44% |
| Branch outcomes | 19,964 / 22,045 | 90.56% |

[CI at `41063155`](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49071213202)
ran 4,867 named tests on each of arm64 and x64. The [composition test](.x/bench/history/2026_12_13_composition_cost/README.md#mutation-check)
detected the return of excessive face comparisons. The [two earlier targeted mutations](.x/bench/history/2026_12_13_remainder/README.md#mutation-checks)
both failed their regression tests. All 138 audited modules have tests and safe Agda
specifications. [Agda double-checks the terms](.x/decisions/0946_double_check_specifications.md)
and all four agx modes check the same sources. Refinement of the native
implementation remains open.

The [pushout tests](.x/bench/history/2026_12_13_pushout_flattening/README.md#mutation-checks)
detected **2 of 2** compiled mutations in side and base comparisons.
The [loop adjunction tests](.x/bench/history/2026_12_13_loop_adjunction/README.md#mutation-checks)
detected **2 of 2** compiled mutations in termination and path endpoints.
The [generated swap test](.x/bench/history/2026_12_13_generated_swaps/README.md#mutation-check)
detected **2 of 2** compiled mutations in pattern inference and replay.
The [local face tests](.x/bench/history/2026_12_13_package_coverage_b15d08d6/README.md#focused-mutation-check)
detected **3 of 3** compiled mutations in deferred boundary checks.
The [projection and nested arrow tests](.x/bench/history/2026_12_13_package_coverage_32e84090/README.md#focused-mutation-check)
detected **5 of 5** compiled mutations in unification and transport.
The [transport and path tests](.x/bench/history/2026_12_13_package_coverage_db30e29e/README.md#focused-mutation-check)
detected **3 of 3** compiled mutations in level handling and path inference.
The [interval family tests](.x/bench/history/2026_12_13_package_coverage_01e4d24d/README.md#focused-mutation-check)
detected **3 of 3** compiled mutations, including one diagnostic change.
The [guarded path tests](.x/bench/history/2026_12_13_package_coverage_8087cd60/README.md#focused-mutation-check)
detected **3 of 3** targeted mutations in endpoint and termination checks.
The [nested point tests](.x/bench/history/2026_12_13_package_coverage_37d1d3c3/README.md#focused-mutation-check)
detected **3 of 3** targeted mutations in the final comparison of path endpoints.
The [generalized level tests](.x/bench/history/2026_12_13_package_coverage_1e1d0719/README.md#focused-mutation-check)
detected **3 of 3** targeted mutations in parameter and binder checks.
The [path occurrence tests](.x/bench/history/2026_12_13_package_coverage_1f83aadc/README.md#focused-mutation-check)
detected **3 of 3** targeted mutations, including two wrong acceptances.
The [closed cell tests](.x/bench/history/2026_12_13_package_coverage_2febab2e/README.md#focused-mutation-check)
detected **3 of 3** targeted mutations, up from 2. The third changed
the diagnostic for an unsupported loop. The [higher cell and function path tests](.x/bench/history/2026_12_13_package_coverage_63c373f2/README.md#focused-mutation-check)
also detected **3 of 3** targeted mutations. The [earlier Cubical cases](.x/bench/history/2026_12_13_package_coverage_8dc89982/README.md#focused-mutation-check)
detected **4 of 4** mutations in path boundaries, carrier inference and
nested operators.

The [first-field tests](.x/bench/history/2026_12_13_package_coverage_de82bcc9/README.md#focused-mutation-check)
detected **4 of 4** hand-picked mutations, up from 3. The added
assertion catches a reversal of the record fields.

The [relation inference tests](.x/bench/history/2026_12_13_package_coverage_27d660db/README.md#focused-mutation-check)
raised detection in `specialize_relation` from 14 to **17 / 31**.
The new cases catch premature specialization, skipping a single carrier
and dropping the inferred arguments from a proof.

The [level constraint tests](.x/decisions/0940_reciprocal_bound_tests.md)
raised mutation detection in `absorb_level_maximum` from 40 to **55 / 71**,
including all 12 mutations of the applied metavariable branch.

The [quotation tests](.x/decisions/0935_quoted_operand_indices.md) detected
**24 / 30** mutations in `reflect_operand`, up from 0 on the same implementation.
Six survived and none timed out.

The [sibling relevance tests](.x/decisions/0926_sibling_relevance.md) raised
mutation detection in `Copatterns.define` from 4 to **8 / 9**. The projection
selector stayed at **5 / 7**. Both reruns covered only those regions.

The [dashboard tests](.x/decisions/0888_dashboard_pairs.md) detected
**97 / 150** mutations, up from 71 on the same implementation.

The [corpus row tests](.x/decisions/0908_ignored_libraries.md)
improved from 175 to **181 / 250** mutations detected on the updated collector.
These focused tests leave 69 survivors with no timeouts or exclusions.

The [mutation tests](.x/bench/history/2026_12_12_branch_coverage_7753ec97/README.md#mutation-testing)
detected **161 / 166 (96.99%)** changes to bounded natural arithmetic.
The [index splitting rerun](.x/bench/history/2026_12_12_record_index_fields/mutations.txt)
detected **256 / 360 (71.11%)** changes, with 104 survivors. Neither run
excluded any mutations or timed out. The lexer tests detected **666 / 817** changes,
with 128 survivors and 23 timeouts. The [size-change tests](.x/decisions/0774_size_change_boundaries.md)
detected **310 / 334** changes, with 19 survivors and 5 timeouts.
The [static map tests](.x/bench/history/2026_12_12_static_map_tests/after.txt)
improved from 123 to **135 / 165**, with 29 survivors and one timeout.

### Performance

Fresh source checks, median, against Agda 2.8.0 on the same Apple M2 Max:

| Module and its imports | agx (s) | Agda 2.8.0 (s) |
| --- | ---: | ---: |
| `Data.Nat.Properties` | 0.41–0.42 | 43.01 |
| `Data.Fin.Properties` | 0.51 | 56.28 |
| `Data.Nat.DivMod` | 0.54 | 63.89 |
| `Data.List.Properties` | 0.66 | 75.47 |
| `Categories.Morphism` | 0.15 | 17.27 |

Registering 4,096 separate rules for one rewrite head took 365 ms after
sharing the active rules, down from 474 ms on the same machine.
[Paired measurements](.x/bench/history/2026_12_12_rewrite_view_reuse/README.md#one-active-head)

Release builds at `dd5fbe1` retire 23–33% fewer instructions than at `4cb7856`
on six checks with equal outcomes, but a serial 12-module check peaks 63% higher.
[Comparison](.x/bench/history/2026_12_11_session_performance_dd5fbe1/README.md)

For a 265 KB document with a long ASCII comment, the median LSP full edit
and outline request fell from 3.19 ms to 1.55 ms with identical replies.
[Comparison](.x/bench/history/2026_12_12_text_index_construction/README.md)

Conditions, samples, and more workloads are in the
[benchmark history](.x/bench/README.md).

![Verification, standard library, Cubical and agda2hs checks, and serial checking time](.x/bench/dashboard.svg)

## Development

Development runs on Apple Silicon macOS and on x86-64/ARM64 Linux. With Nix
(flakes enabled):

```sh
./x setup      # pinned OxCaml toolchain and fixtures
./x check      # formatting, audits, specifications, and native tests
./x test       # native tests only
./x oracle     # upstream Agda 2.8.0 oracle
```

`nix run .#x -- <task>` runs the same tasks. Without Nix, provide Git, a C
toolchain, Rust 1.94+, OCaml, opam, autoconf, automake, pkg-config, and rsync.
`./x setup` then installs the pinned switch in `_opam/`.
[All tasks and options](.x/README.md)

Run the checker after building:

```sh
_build/default/agda-oxide/bin/agx.exe check .x/fixtures/owned/identity.agda
```

Distributed agx executables need no Nix, opam, Dune, Rust, or Agda.
[CLI](agda-oxide/bin/README.md)

## Workspace

| Directory | Responsibility |
| --- | --- |
| [`agda-oxide/`](agda-oxide/README.md) | Agda syntax, semantics, tooling, and the `agx` entrypoint |
| [`lib/`](lib/README.md) | Language-independent libraries |
| [`apps/wasm_editor/`](apps/wasm_editor/README.md) | Browser playground |
| [`.x/`](.x/README.md) | Development tasks, verification, benchmarks, fixtures, and [decisions](.x/decisions/README.md) |

## License

Original agx code is [MIT licensed](LICENSE). Fixtures and dependencies keep
their own licenses. [Licensing and provenance](.x/verify/licensing.md)
