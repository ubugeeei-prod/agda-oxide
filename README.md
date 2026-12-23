# agda-oxide (Ag2O)

![agda-oxide, an Agda toolchain in OxCaml, with an engraving of Euclid](.x/assets/readme_hero.jpg)

Ag2O is an Agda type checker, formatter, linter and language server written in OxCaml.
The name pairs Agda 2 with Ag₂O, silver(I) oxide. Components come with
[Agda specifications and proofs](agda-oxide/aot/lower.agda); end-to-end verification is still open.

It also runs checked programs. The [AOT compiler](agda-oxide/aot/README.md) builds `Nat → Nat`
programs with [Cranelift](lib/cranelift/README.md) (`ag2o build --nat -o app file.agda`),
[RuntimeJIT](agda-oxide/jit/runtime/README.md) runs them (`ag2o run --nat 0,2,7 file.agda`),
and [EvalJIT](agda-oxide/jit/eval/README.md) speeds up evaluation inside the type checker.

[Documentation](https://ag2o.dev/docs/) · [Playground](https://ag2o.dev/playground/) · [CLI](agda-oxide/bin/README.md) · [Roadmap](agda-oxide/roadmap.md) · [Benchmarks](.x/bench/README.md)

## Package coverage

<a name="pinned-package-coverage"></a>

**Goal: check every module that Agda 2.8.0 accepts.**

| Package | Checked | Coverage |
| --- | ---: | ---: |
| [Agda standard library v2.4](.x/bench/history/2026_12_15_package_replay/README.md#standard-library-v24) | 1,187 / 1,187 | 100.00% |
| [Cubical upstream `f92da774`](.x/bench/history/2026_12_23_cubical_abbreviated_types/README.md) | ≥1,070 / 1,257 | 85.12% |
| [agda2hs v1.4](.x/bench/history/2026_12_13_package_coverage_014ef8eb/cumulative_agda2hs.json) | 103 / 103 | 100.00% |
| [agda-categories](.x/bench/history/2026_12_21_enriched_underlying_pseudofunctor/README.md) | ≥490 / 502 | 97.61% |
| [Owned Agda libraries](.x/bench/history/2026_12_15_branch_fields/README.md#combined-checks-at-b73f4d3c) | 79 / 79 | 100.00% |
| [47 additional projects](.x/bench/history/2026_12_23_unimath_alternating_concrete_groups/README.md) | ≥6,576 / 6,760 | 97.28% |
| &emsp;↳ [logrel-MLTT](.x/bench/history/2026_12_23_unimath_alternating_concrete_groups/README.md#coverage-by-project) | 94 / 94 | 100.00% |
| &emsp;↳ [agda-core](.x/bench/history/2026_12_23_unimath_alternating_concrete_groups/README.md#coverage-by-project) | 25 / 25 | 100.00% |
| &emsp;↳ [Cubical Mini](.x/bench/history/2026_12_21_declaration_operands/README.md) | 546 / 546 | 100.00% |
| &emsp;↳ [agda-unimath](.x/bench/history/2026_12_23_unimath_alternating_concrete_groups/README.md#coverage-by-project) | ≥3,037 / 3,071 | 98.89% |
| &emsp;↳ [TypeTopology](.x/bench/history/2026_12_23_unimath_alternating_concrete_groups/README.md#coverage-by-project) | ≥1,012 / 1,035 | 97.78% |

<details>
<summary>How we count</summary>

- A module counts when `ag2o check` accepts it and its imports, each within its own
  [step budget](.x/decisions/2284_per_module_step_budget.md).
- ≥ marks a lower bound.
- The 47 additional projects have 9,424 files. We leave out
  [2,664 that Agda 2.8.0 rejects](.x/bench/history/2026_12_22_agda_acceptance/README.md). Counting them gives 69.78%.
- [All 52 pinned projects](.x/bench/history/2026_12_23_unimath_alternating_concrete_groups/README.md#pinned-inventory) together reach 8,538 / 12,343 (69.17%).
  This includes Cubical v0.9 and Agda's primitive sources, but not upstream Cubical or
  our own libraries.
- [16 of the 47 additional projects](.x/bench/history/2026_12_23_unimath_alternating_concrete_groups/README.md#coverage-by-project) reach 100%.
- For 131 files in HoTT-Agda, IAL, Cedille, Schmitty and x86-agda, we pass the source roots explicitly.
- Files shared by [three Cubical versions](.x/bench/history/2026_12_15_sealed_matches/README.md#additional-projects) count once.
- [Cubical v0.9](.x/bench/history/2026_12_14_function_lines/README.md#cubical-v09) stops at 172 / 1,091 on one
  [square endpoint](.x/decisions/0705_square_endpoint_oracle.md), so we track the upstream revision.
- The [fixture guide](.x/fixtures/README.md#coverage-goal) explains which modules the goal leaves out.

</details>

<details>
<summary>Language compatibility with Agda 2.8.0</summary>

<!-- feature-matrix:start -->
The [feature suite](.x/fixtures/owned/features/README.md) agrees with Agda 2.8.0
on **1015 / 1076 cases (94.33%)** across 50 chapters.
Ag2O accepts 577 of 610 positive cases and rejects 438 of 466 negative cases.
There are 61 unsupported cases, 0 exhausted, 0 other mismatches,
0 known wrong acceptances and 0 unrecorded cases.
<!-- feature-matrix:end -->

</details>

## Self-hosting

Ag2O checks all 424 `.agda` specifications and proofs under `agda-oxide/` and `lib/`
with `--safe --without-K` under each of its four evaluators (six modules that
postulate JavaScript bindings drop `--safe`). Pinned Agda 2.8.0 checks the same
files with `--double-check`. Of 8,306 deliberately broken mutants that Agda rejects,
Ag2O accepted none.

| Checking 331 specifications from source | Agda 2.8.0 | Ag2O |
| --- | ---: | ---: |
| CPU time, sum of per-file medians | 86.9 s | 5.8 s |
| `lib/natural` and `lib/nat128` only (7 files) | 8.9 s | 3.1 s |

This shows agreement with Agda, not that the OCaml implementation refines the specifications.
[Method, mutants, timings and data](.x/bench/history/2026_12_16_self_hosted_specifications/README.md);
[current timings](.x/bench/history/2026_12_17_natural_specifications/README.md)

## Performance

Median CPU seconds to check a module and its imports from source
(AMD EPYC, three fresh processes after a warmup, 2026-12-23).

| Module | Ag2O `0a3736fde` | Agda 2.8.0 |
| --- | ---: | ---: |
| `Data.Nat.Properties` | 0.28 | 22.98 |
| `Data.Fin.Properties` | 0.35 | 30.07 |
| `Data.Nat.DivMod` | 0.39 | 31.82 |
| `Data.List.Properties` | 0.49 | 39.03 |
| `Categories.Morphism` | 0.12 | 9.58 |

Both checkers accept all five. Fresh checks only; reusing Agda interfaces changes the picture substantially.
[Method, memory and samples](.x/bench/history/2026_12_23_bottlenecks/README.md#agda-280)
· [Library lookup costs](.x/bench/history/2026_12_15_library_directory_reads/README.md)

## Bottlenecks

What stops the 392 modules that were left on 2026-12-23
([every file and method](.x/bench/history/2026_12_23_bottlenecks/README.md)):

| Modules left | Out of time or budget | Diagnostic |
| --- | ---: | ---: |
| Cubical upstream | 186 / 191 | 5 |
| agda-categories | 12 / 12 | 0 |
| 47 additional projects | 77 / 189 | 112 |

Most of the remaining coverage waits on speed. Evaluation takes at least 39% of
CPU time and garbage collection at least 23%.

## Editors

`ag2o editor setup` connects every editor it finds to this `ag2o`, offline and reversibly.
[Editor setup](agda-oxide/editors/README.md#editor-setup) ·
[Neovim](agda-oxide/editors/neovim/README.md) ·
[Emacs](agda-oxide/editors/emacs/README.md) ·
[Protocol](agda-oxide/lsp/interaction_protocol.md)

## Community

**Maintainers** · [ubugeeei](https://github.com/ubugeeei) · [mizchi](https://github.com/mizchi) · [t3tra](https://github.com/t3tra-dev)

Issues and pull requests are closed. Use [GitHub Discussions](https://github.com/ubugeeei-prod/agda-oxide/discussions)
for questions, bug reports and ideas. To join development, reach out to
[@ubugeeei](https://github.com/ubugeeei).

## Development

We practice [Agentic Trunk Based Development](https://ag2o.dev/docs/#agentic-trunk-based-development):
developers and AI agents push small commits straight to `main` and fix collisions right away.

On Apple Silicon macOS or x86-64/ARM64 Linux with Nix flakes:

```sh
./x setup
./x check
_build/default/agda-oxide/bin/ag2o.exe check .x/fixtures/owned/identity.agda
```

`nix run .#x -- check` also works. Without Nix, install Git, a C toolchain,
Rust 1.94+, OCaml, opam, autoconf, automake, pkg-config and rsync first.
The CLI is `ag2o`; `agx` remains an alias.

[Development tasks](.x/README.md) · [Architecture](agda-oxide/README.md) · [Decisions](.x/decisions/README.md)

## License

Original Ag2O code is [MIT licensed](LICENSE). Fixtures and dependencies keep
their own licenses. [Licensing and provenance](.x/verify/licensing.md)
