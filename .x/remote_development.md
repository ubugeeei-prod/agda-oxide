# Remote validation and measurement

CI runs native verification on Blacksmith x64 32-vCPU and ARM64 16-vCPU runners.
The small checkout job uses 2 vCPU, and the upstream Agda oracle runs beside
verification on an 8-vCPU runner. The LSP I/O benchmark and the Testbox
hydration use 32-vCPU runners. Choose runner sizes by measured elapsed time
and useful parallelism; do not restrict builds or benchmarks to the smallest tier.
Actual environment data and full verification/oracle logs are retained as workflow
artifacts for 30 days. Runner labels alone are not hardware measurements.

## Keeping main verified

The main push group keeps the running verification and queues the latest
pending push. A newer push can replace an older pending run. Each run checks
the commit that triggered it. `ci.yml` also runs every two hours (`23 */2 * * *`)
and on `workflow_dispatch`. Scheduled, dispatched, and push runs use separate
concurrency groups. Verification jobs on `main` record the Ag2O benchmarks.

Look up CI by the full commit SHA and watch the matching run to completion.
Replace `<run-id>` with the returned `databaseId`.

```sh
gh run list --workflow ci.yml --branch main --commit "$sha" \
  --json databaseId,headSha,event,status,conclusion,url
gh run watch <run-id> --exit-status
```

If there is no run for the current main head, `gh workflow run ci.yml --ref main`
can start one. The dispatch resolves the branch when GitHub accepts it. Check
the resulting `headSha` against the intended commit before recording success.

## Toolchain sticky disks

Workflows hydrate toolchains from [Blacksmith sticky disks](https://docs.blacksmith.sh/blacksmith-caching/dependencies-sticky-disks)
(`useblacksmith/stickydisk`), not from `actions/cache`. A job mounts a clone of
the last committed snapshot of each key, and the snapshot is committed when a
successful job ends. Concurrent jobs never share a live disk.

| Disk | Path | Key inputs |
| --- | --- | --- |
| `agx-nix-v1` | `/nix` | arch, `flake.nix`, `flake.lock` |
| `agx-opam-v2` | `~/.agx_opam` (opam root and local switch) | arch, `x --plan setup`, `flake.nix`, `flake.lock` |
| `agx-cargo-registry-v1` | `~/.cargo/registry` | arch, Cranelift `Cargo.toml` and `Cargo.lock` |
| `agx-cranelift-v1` | `.tools/cranelift` (Cargo target) | arch, Cargo files, `flake.nix`, `flake.lock` |
| `agx-wasm-nix-v1`, `agx-wasm-opam-v2` | as above, plus Binaryen and `wasm_of_ocaml` | as above, plus the pinned versions |
| `agx-playwright-v1` | `~/.cache/ms-playwright` | arch, `apps/pnpm-lock.yaml` |

- **Key on what defines the content.** No key has a prefix fallback, so the opam
  key hashes the printed setup plan, not all of `.x/x.ml`. Editing a task keeps
  the warm switch, and changing a pinned package, repository, or the flake
  formats a new disk. The plan is written to `.tools/setup_plan` before the
  opam disk is mounted.
- **Commit once.** Disks use `commit: if-missing`, so only the first successful
  job that formatted a key commits it. Later jobs discard their writes. A
  snapshot therefore never mixes runs, and x64 and arm64 never share a key.
  Several jobs can format the same new key concurrently, and each commits a
  complete toolchain. Pull requests and Testbox sessions mount the disks with
  `commit: false`. A failing job commits nothing, so a red `main` leaves a new
  key unpopulated until a job passes.
- **Never cache results.** `_build`, the Dune cache, and the Agda proof stamps in
  `.tools/check_cache` stay off the disks, so `check --full --no-cache` still
  rebuilds and rechecks everything. The Cargo target directory holds only the
  Cranelift bridge build that the previous cache also kept. Cargo rebuilds the
  local crate from its fingerprints.
- **Switch layout.** opam refuses to create a switch in an existing directory,
  including a mount point, and it treats a switch inside its root as a global
  switch. The opam disk is therefore mounted at `~/.agx_opam`. `~/.opam` links
  to `~/.agx_opam/root`, and when a retained switch exists, `_opam` links to
  `~/.agx_opam/_opam`. A job that builds a fresh switch copies it there before
  the disk is committed.
- **Invalidate.** Bump the version in a key, or delete it with
  `useblacksmith/stickydisk-delete` or the Blacksmith CLI. Unused disks are
  evicted after seven days.

### Measured hydration (2026-12-11, dispatched runs)

Hydration means every step from Nix installation through `x setup`, including
cache restores, disk mounts, the plan, and switch linking. The `actions/cache`
baselines come from [CI run 48822462361](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48822462361)
and [Wasm run 48822522450](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48822522450).
The warm sticky-disk numbers come from [CI run 48832565194](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48832565194),
[LSP run 48832571590](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48832571590),
and [Wasm run 48834919059](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48834919059).

| Job | `actions/cache` hydration | Sticky-disk hydration | Job total before | Job total after |
| --- | ---: | ---: | ---: | ---: |
| verification x64 | 25 s | 6 s | 109 s | 73 s |
| verification arm64 | 58 s | 12 s | 152 s | 110 s |
| oracle (8 vCPU) | 30 s | 6 s | 139 s | 90 s |
| Website build | 34 s | 9 s | 96 s | 54 s |

The Wasm build-and-test step also fell from 28 s to 13 s because the Playwright
browsers come from a disk. Formatting a new opam key builds OxCaml from source.
That took 551 to 652 s on x64 and about 1,245 s on arm64, so a pinned-package or
flake change makes one slow run per architecture.

## Testboxes

`.github/workflows/testbox.yml` hydrates the pinned environment and compiles the
tools on a 32-vCPU runner. It supports Blacksmith's begin/run protocol and an
empty-ID hydration-validation mode. The workflow itself does not run the suite;
the warm box is intended for repeated commands against local changes.

With a separately authenticated Blacksmith CLI:

```sh
blacksmith testbox warmup testbox.yml --job testbox --idle-timeout 10
blacksmith testbox run --id <returned-id> "nix run .#x -- check"
blacksmith testbox run --id <returned-id> "nix run .#x -- oracle"
blacksmith testbox stop --id <returned-id>
```

Reuse a session within a task and stop it when finished. Use an organization token
for shared machine agents through Blacksmith's supported authentication flow.
Never put credentials in this repository or reports. The local CLI was installed
under ignored `.tools/bin/` with automatic updates disabled; no Blacksmith
organization authentication was present when this integration was prepared.
Hydration validation is not evidence that an authenticated Testbox session ran.

## Benchmarks

Use the [performance tool](bench/README.md) for timing and heap measurements of
infrastructure primitives. For a remote comparison, retain full base/head SHAs,
compiler and fixture revisions, CPU/memory/cgroup data, flags, warmup rules, raw
repetitions, checksums, failures, and paired execution order. Keep cold builds,
warm builds, no-op edits, and semantic edits separate. Preserve slower samples
and report limitations alongside the results.

Blacksmith is development infrastructure, not a dependency of agx executables.
