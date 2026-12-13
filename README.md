# agda-oxide (agx)

![agda-oxide, an Agda toolchain in OxCaml, with an engraving of Euclid](.x/assets/readme_hero.jpg)

An Agda type checker, formatter, linter and language server written in OxCaml.
The implementation comes with [Agda specifications and proofs](agda-oxide/aot/lower.agda)
for individual components. End-to-end verification is still open.

The [AOT compiler](agda-oxide/aot/README.md) uses [Cranelift](lib/cranelift/README.md)
to build native executables for closed scalar programs. The experimental
[JIT](agda-oxide/jit/README.md) generates code for Boolean type families during checking.

[Try the playground](https://ubugeeei-prod.github.io/agda-oxide/playground/) · [CLI](agda-oxide/bin/README.md) · [Roadmap](agda-oxide/roadmap.md) · [Benchmarks](.x/bench/README.md)

## Package coverage

<a name="pinned-package-coverage"></a>

Each module must pass `agx check` with its imports. ≥ marks a lower bound.
[All 45 pinned projects](.x/fixtures/README.md#project-coverage) target 100%.

| Package | Checked | Coverage |
| --- | ---: | ---: |
| [Agda standard library v2.4](.x/bench/history/2026_12_13_two_sphere/README.md#whole-list-replays-at-41063155) | 1,187 / 1,187 | 100% |
| [Cubical upstream `f92da774`](.x/bench/history/2026_12_13_record_composition/README.md) | ≥652 / 1,257 | 51.87% |
| [Cubical v0.9](.x/bench/history/2026_12_13_remainder/README.md#pinned-packages) | 171 / 1,091 | 15.67% |
| [agda2hs v1.4](.x/bench/history/2026_12_13_package_coverage_014ef8eb/cumulative_agda2hs.json) | 103 / 103 | 100% |
| [agda-categories](.x/bench/history/2026_12_13_category_indices/README.md#deadline-retries) | ≥453 / 502 | 90.24% |
| [40 additional projects](.x/bench/history/2026_12_13_record_operators/README.md#additional-projects) | ≥1,186 / 7,647 | 15.51% |

Cubical upstream fixes a [square endpoint](.x/decisions/0705_square_endpoint_oracle.md)
in a dependency shared by 919 of the 920 failing v0.9 modules.

<details>
<summary>Language compatibility with Agda 2.8.0</summary>

<!-- feature-matrix:start -->
The [feature suite](.x/fixtures/owned/features/README.md) agrees with Agda 2.8.0
on **981 / 1067 cases (91.94%)** across 50 chapters.
agx accepts 554 of 606 positive cases and rejects 427 of 461 negative cases.
There are 84 unsupported cases, 0 exhausted, 2 other mismatches,
0 known wrong acceptances and 0 unrecorded cases.
<!-- feature-matrix:end -->

</details>

## Development

On Apple Silicon macOS or x86-64/ARM64 Linux with Nix flakes enabled, run

```sh
./x setup
./x check
_build/default/agda-oxide/bin/agx.exe check .x/fixtures/owned/identity.agda
```

Run tasks directly with Nix, for example `nix run .#x -- check`.
Without Nix, install Git, a C toolchain, Rust 1.94+, OCaml, opam, autoconf,
automake, pkg-config and rsync before `./x setup`.

[Development tasks](.x/README.md) · [Architecture](agda-oxide/README.md) · [Decisions](.x/decisions/README.md)

## License

Original agx code is [MIT licensed](LICENSE). Fixtures and dependencies keep
their own licenses. [Licensing and provenance](.x/verify/licensing.md)
