# agda-oxide (Ag2O)

![agda-oxide, an Agda toolchain in OxCaml, with an engraving of Euclid](.x/assets/readme_hero.jpg)

Ag2O is an Agda type checker, formatter, linter and language server written in OxCaml.
The name pairs Agda 2 with Ag₂O, the formula for silver(I) oxide.
The implementation comes with [Agda specifications and proofs](agda-oxide/aot/lower.agda)
for individual components. End-to-end verification is still open.

The [AOT compiler](agda-oxide/aot/README.md) uses [Cranelift](lib/cranelift/README.md)
to build closed programs with natural recursion and standalone `Nat → Nat`
functions with `ag2o build --nat -o app file.agda`. [RuntimeJIT](agda-oxide/jit/runtime/README.md)
runs checked programs with pattern matching and bounded recursion, including
[direct Fibonacci](agda-oxide/jit/runtime/README.md#two-preceding-answers).
Run a batch with `ag2o run --nat 0,2,7 file.agda`.
[EvalJIT](agda-oxide/jit/eval/README.md) targets evaluation inside
the type checker, including [Boolean type families](agda-oxide/semantics/core/README.md#evaluator-modes).

[Documentation](https://ag2o.dev/docs/) · [Playground](https://ag2o.dev/playground/) · [CLI](agda-oxide/bin/README.md) · [Roadmap](agda-oxide/roadmap.md) · [Benchmarks](.x/bench/README.md)

## Editors

`ag2o editor setup` installs the editor clients bundled in the executable
and points them at this `ag2o`. It finds the editors on the machine. Before
it changes a configuration file, it saves a backup. It adds one marked
block or setting and records every change, so `update` and `uninstall`
change only what setup added. It works offline.

```sh
ag2o editor setup            # every editor found on this machine
ag2o editor setup --dry-run  # show each change without writing
ag2o editor doctor           # check the server, editor versions and setup
ag2o editor update           # after upgrading ag2o
```

[Editor setup](agda-oxide/editors/README.md#editor-setup) ·
[Neovim](agda-oxide/editors/neovim/README.md) ·
[Emacs](agda-oxide/editors/emacs/README.md) ·
[Protocol](agda-oxide/lsp/interaction_protocol.md)

## Package coverage

<a name="pinned-package-coverage"></a>

Each module must pass `ag2o check` with its imports. The step budget
applies to each module's own check, the root and every import alike
([decision 2284](.x/decisions/2284_per_module_step_budget.md)).
≥ marks a lower bound.
[All 52 pinned projects](.x/fixtures/README.md#project-coverage) target 100%.

| Package | Checked | Coverage |
| --- | ---: | ---: |
| [Agda standard library v2.4](.x/bench/history/2026_12_15_package_replay/README.md#standard-library-v24) | 1,187 / 1,187 | 100% |
| [Cubical upstream `f92da774`](.x/bench/history/2026_12_17_cubical_polynomial_notation_mod_two/README.md) | ≥969 / 1,257 | 77.09% |
| [agda2hs v1.4](.x/bench/history/2026_12_13_package_coverage_014ef8eb/cumulative_agda2hs.json) | 103 / 103 | 100% |
| [agda-categories](.x/bench/history/2026_12_16_spans_properties/README.md) | ≥485 / 502 | 96.61% |
| [Owned Agda libraries](.x/bench/history/2026_12_15_branch_fields/README.md#combined-checks-at-b73f4d3c) | 79 / 79 | 100% |
| [47 additional projects](.x/bench/history/2026_12_16_per_module_remaining/README.md) | ≥4,560 / 9,424 | 48.39% |

[10 of the 47 additional projects](.x/bench/history/2026_12_16_per_module_remaining/README.md#coverage-by-project) reach 100%, including stdlib-classes (98/98) and PLFA (26/26).
The total includes 87 files checked with explicit source roots in HoTT-Agda and IAL.
We count each file once across [three Cubical versions](.x/bench/history/2026_12_15_sealed_matches/README.md#additional-projects).

<details>
<summary>How does Cubical v0.9 compare?</summary>

[Cubical v0.9](.x/bench/history/2026_12_14_function_lines/README.md#cubical-v09) passed **172 / 1,091 (15.77%)**.
All 919 remaining checks stop at the same [square endpoint](.x/decisions/0705_square_endpoint_oracle.md)
in `Equiv.Properties`. We track progress on the upstream revision that fixes it.

</details>

<details>
<summary>Language compatibility with Agda 2.8.0</summary>

<!-- feature-matrix:start -->
The [feature suite](.x/fixtures/owned/features/README.md) agrees with Agda 2.8.0
on **1011 / 1076 cases (93.96%)** across 50 chapters.
Ag2O accepts 574 of 610 positive cases and rejects 437 of 466 negative cases.
There are 65 unsupported cases, 0 exhausted, 0 other mismatches,
0 known wrong acceptances and 0 unrecorded cases.
<!-- feature-matrix:end -->

</details>

## Self-hosting

Ag2O checks the Agda specifications and proofs of its own implementation:
all 424 `.agda` files under `agda-oxide/` and `lib/`. It uses the options Agda
needs, `--safe --without-K`. The exception is six modules that postulate
JavaScript bindings, which are checked without `--safe`. CI checks every file
with each of the four type-checking evaluators. Pinned Agda 2.8.0 checks the
same files with `--double-check`.

To see whether this check rejects what it should, we broke the specifications
on purpose. Ag2O accepted none of the 8,306 mutants that Agda rejects, and
its four evaluators always agreed.

| Checking 331 specifications from source | Agda 2.8.0 | Ag2O |
| --- | ---: | ---: |
| CPU time, sum of per-file medians | 86.9 s | 15.3 s |
| `lib/natural` and `lib/nat128` only (7 files) | 8.9 s | 12.8 s |

These checks show that Ag2O accepts its own specifications as Agda does.
They do not show that the OCaml implementation refines them.
[Method, mutants, timings and data](.x/bench/history/2026_12_16_self_hosted_specifications/README.md)

## Performance

Median CPU seconds to check one module and its imports from source on an
Apple M5 Pro. Each checker ran in three fresh processes after one warmup.

| Module | Ag2O `e8da3c978` | Agda 2.8.0 |
| --- | ---: | ---: |
| `Data.Nat.Properties` | 0.30 | 43.98 |
| `Data.Fin.Properties` | 0.36 | 49.82 |
| `Data.Nat.DivMod` | 0.41 | 50.21 |
| `Data.List.Properties` | 0.50 | 61.01 |
| `Categories.Morphism` | 0.11 | 13.61 |

Both checkers accepted these five roots. The comparison covers fresh
checks only. Reusing Agda interfaces can change the result substantially.
[Commands, raw samples and limitations](.x/bench/history/2026_12_15_fresh_sources/README.md)
· [Library lookup costs](.x/bench/history/2026_12_15_library_directory_reads/README.md)

## Community

**Maintainers** · [ubugeeei](https://github.com/ubugeeei) · [mizchi](https://github.com/mizchi) · [t3tra](https://github.com/t3tra-dev)

Issues and pull requests are closed. Use [GitHub Discussions](https://github.com/ubugeeei-prod/agda-oxide/discussions)
for questions, bug reports and ideas. To join development, reach out to
[@ubugeeei](https://github.com/ubugeeei).

## Development

We practice [Agentic Trunk Based Development](https://ag2o.dev/docs/#agentic-trunk-based-development).
Several developers work in parallel with AI agents and push small commits straight
to `main`. When changes collide or CI fails, agents help fix the breakage right away.

On Apple Silicon macOS or x86-64/ARM64 Linux with Nix flakes enabled, run

```sh
./x setup
./x check
_build/default/agda-oxide/bin/ag2o.exe check .x/fixtures/owned/identity.agda
```

The CLI is `ag2o`. The `agx` alias still works.
Run tasks directly with Nix, for example `nix run .#x -- check`.
Without Nix, install Git, a C toolchain, Rust 1.94+, OCaml, opam, autoconf,
automake, pkg-config and rsync before `./x setup`.

[Development tasks](.x/README.md) · [Architecture](agda-oxide/README.md) · [Decisions](.x/decisions/README.md)

## License

Original Ag2O code is [MIT licensed](LICENSE). Fixtures and dependencies keep
their own licenses. [Licensing and provenance](.x/verify/licensing.md)
