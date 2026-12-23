# Development workspace

This directory owns Ag2O development workflows, pinned fixtures, and benchmark
workloads. Reusable test, measurement, mutation, and process libraries live
under `lib/`. [Workspace libraries](../lib/README.md)

| Directory | Responsibility |
| --- | --- |
| `x.ml` | The task program behind `./x` |
| `dev_environment.ml`, `test_run.ml` | Its captured Nix development shell and its background test runs |
| [`verify/`](verify/licensing.md) | `check`, `test`, and `oracle`: audits, proofs, native tests, and the fixture manifest |
| [`bench/`](bench/README.md) | Benchmarks, the compatibility corpus collector, the dashboard, and recorded history |
| [`fixtures/`](fixtures/README.md) | Pinned upstream corpora and owned accepted and rejected cases |
| `cover/`, `mutate/`, `snap/`, `replay/` | The `cover`, `mutate`, `snap`, and `replay` task programs |
| [`source_cases/`](source_cases/README.md) | Test helpers that check Agda sources through the real pipeline |
| `unicode/` | The generator for the Unicode property tables in `lib/text/unicode` |
| [`decisions/`](decisions/README.md) | Decision records |

Run development tasks through the owned native entrypoint:

```sh
./x setup
./x check
./x oracle
```

Nix bootstraps the small standard-library-only executable without an existing
opam switch. `setup` checks out the pinned fixtures and installs the pinned
OxCaml, Dune, and OCamlFormat development tools. The same task source is built
and tested with OxCaml in the workspace. Distributed Ag2O executables do not use
this bootstrap or require these developer tools.

Nix is optional. With OCaml and opam already installed, use the source entrypoint
to initialize the pinned local switch:

```sh
./x setup
./x check
```

The [root README](../README.md#development) lists the system prerequisites.
`--system` runs the task in the caller's environment instead of the captured
`nix develop` environment. It can be combined with `--plan` in either order.
The platform wrapper only selects the bootstrap; task logic stays in OxCaml.

The tracked `./x` launcher runs `_build/default/.x/x.exe` only when that
executable is at least as new as `.x/x.ml`, `.x/dev_environment.ml` and
`.x/test_run.ml`. Otherwise it falls back, in order, to `nix run .#x`, to
`ocaml` loading the modules via `.x/bootstrap.ocaml` with `--system`, and to the
same through `opam exec`. `x.ps1` provides the PowerShell entrypoint.
`--system` does not change that order, so with a stale executable and Nix
installed, `./x --system` still bootstraps through `nix run`.

A change to either source makes the native executable stale. The Nix app
compiles the two launcher modules directly with the bundled Unix library.
`nix build .#x` still produces the full Dune package. To restore the native
path, rebuild the task executable.

```sh
opam exec --switch=. -- dune build .x/x.exe
```

`./x setup` and `./x build` also rebuild it. Avoid launching tasks through
`dune exec`: tasks may invoke Dune themselves and must not retain a parent Dune
build session.

| Task | Behavior |
| --- | --- |
| `setup` | Initialize fixtures and the pinned development switch |
| `build` | Compile all targets with development warnings |
| `clean` | Remove the build directory and other files that Dune generated |
| `test` | Show progress and wait for native and integration tests to finish |
| `test --background` | Start a detached run on Unix and print the run ID and log path |
| `test --status [ID]` | Show recent progress and the outcome when available |
| `test --wait [ID]` | Follow progress to completion and return the test exit code |
| `test --foreground` | Explicit alias for the default synchronous run |
| `check` | Check formatting, dependency and production I/O boundaries, licenses, specifications (upstream Agda and Ag2O), and tests |
| `fmt` / `fmt-check` | Apply / verify source formatting |
| `oracle` | Check compatibility fixtures with pinned upstream Agda |
| `corpus` | Collect per-file Ag2O outcomes for the pinned compatibility fixtures |
| `toolchain` | Print resolved developer tool versions |
| `bench` / `bench-agda` | Measure primitives / production checking stages |
| `bench-lsp` | Measure native LSP pipe round trips and disk versus editor import reads |
| `bench-lsp-session` | Replay keystrokes, hovers and queries on a real file and report editor latency and server memory |
| `profile` | Sample heap allocations with source locations |
| `benchmark` | Retain raw measurements and their environment |
| `dashboard` | Render the README figure after a successful `check --full` |
| `mutate` | Report mutants of a directory that its tests do not notice |
| `cover` | Report the lines and decision outcomes that no test reaches |
| `replay` | Check freshly seeded differential cases with pinned Agda |
| `snap` | Collect, review, and accept explicit test snapshot proposals |

`./x check` and `./x test` rerun Dune test actions when their dependencies
change. The full workspace audits still run during `check`, which also reuses
successful Agda checks when their inputs match. Specification checks and
their negative controls run Agda with [internal double checking](decisions/0946_double_check_specifications.md).
`./x check --full` reruns all
test actions and Agda checks and writes the verification report used by the
dashboard. Add `--no-cache` to bypass Agda proof stamps and Dune's shared build
cache. `--no-cache` also implies `--full`. Dune still reuses unchanged artifacts
in the existing build directory during a forced verification.

Both `./x test` and `nix run .#x test` wait for the native graph to finish
and return its exit code. The launcher shows environment preparation before
entering Nix, then verifier and test progress. The outer `nix run` may
need time to fetch or build the launcher before it can print anything.

On Unix, use `./x test --background` or `nix run .#x -- test --background`
to detach. Exit zero at launch confirms dispatch only. A second launch
while the worker is active points to the existing run. Start another run
after it finishes to include later edits. The worker waits for other x tasks
in the same worktree. Separate worktrees can run in parallel.

```sh
./x test --background
./x test --wait
```

Use `./x test --status` for a progress update. It returns 3 while work is
in progress, so a script using `set -e` can stop before reaching `--wait`.
Both observers default to the most recent background run in this worktree.
Append the printed run ID to follow a specific run. Once complete, both
commands return the test exit code. Progress and final status stay in
`.tools/test_runs/<ID>/`. A missing result after the worker exits is an
error. With Nix, use `nix run .#x -- test --wait ID` to pass the flags
through to the launcher. Windows supports synchronous runs only.

The worker prints its detailed log directory when the native phase starts. The status
line shows elapsed time while Dune prepares the targets, then the pass count
and latest case. For fixture checks, `hir / ex18_skip_single_rec.agda` gives
the dump kind and filename. For source conformance, `3/8 / WithK.agda`
identifies the shard and filename. The stdout and stderr logs retain full
paths and case descriptions as the build writes them. When Dune reuses all
test results, the summary reads `test targets current`.

Keep snapshot baselines in `.snap/` next to their test suites. Run
`./x snap test` to collect snapshot mismatches. Pass Dune aliases to limit
the run. `./x snap list` names the pending proposals, `./x snap review [PATH]`
displays them, and `./x snap accept PATH` or `./x snap reject PATH` settles one. All of them use `AGX_SNAP_DIR` as the proposal store when it is
set, and `.tools/snap` otherwise. [Snapshot tests](../lib/snap/README.md)

After accepting feature snapshots, run `./x feature-matrix` and commit
the chapter, matrix and root README changes together. `./x check` verifies
the language coverage summary against the recorded cases. Package and
native test coverage have separate reports tied to measured revisions.

`./x cover` builds the implementations under `lib/` and `agda-oxide/` with
every region counted, runs the whole suite, and prints line and outcome
coverage for each file. Name directories to measure fewer files, and pass
`--tests DIRECTORY` to run only the tests below it. `--missed` lists what no
test reached; `.tools/coverage/report.txt` always has that list and
`.tools/coverage/coverage.json` has the counts. The build happens in
`_build_cover/`, so the working tree is never changed.
[Coverage regions](../lib/cover/cover.mli)

`./x replay --seed N` writes 1,000 cases from seed N with each seeded
differential generator in the elaboration tests, checks them with pinned
Agda, and lists every case where Ag2O's verdict differs. It fails when Ag2O
accepts a case that Agda rejects. Name generators to replay fewer, pass
`--seed` again for more seeds, and `--count`, `--jobs`, and `--timeout` to
size the run. The cases, Agda's logs, and `report.txt` stay under
`.tools/replay/`; `--list` names the generators.

Interactive runs show the active phase and its counts on one updating line.
The native test phase also leaves a checkpoint in terminal history every
ten seconds.
Phase summaries show elapsed time. Color marks progress and outcome glyphs,
and automatic color respects `NO_COLOR` and `TERM=dumb`. Use
`--color auto|always|never` to choose a color policy. Redirected runs default
to compact output for `build` and `check`. The `test` task keeps progress in
redirected logs, with a native activity line at most once every five seconds.
Use `--output compact` to keep only phase records.

During `build`, feature-outcome rules write their results to their Dune targets.
Errors remain visible, and `test` checks the outcomes by chapter.

Full checks use the same view for workspace audits, Agda proofs, and native
tests. The proof phase reports completed specifications and retains the output
of every invocation. Agda checks independent directories concurrently, with
up to eight workers by default. Set `AGX_PROOF_JOBS` to a value from 1 to 16 to
change the bound. Set `DUNE_JOBS` to control the separate native build graph.

For a concise synchronous run, use `./x --output compact --color never test`.
Compact mode keeps phase totals, hides live activity, and bounds failure
excerpts to 1,600 characters. Complete child stdout and stderr, including named
behaviors, remain in `.tools/check_logs/`. Successful runs also print the log
directory. `AGX_DEV_OUTPUT=compact` and `AGX_DEV_COLOR=never` set defaults;
explicit flags take precedence.

`--plan` shows the planned commands without executing them. Tasks do not
interpret command text through a shell. Foreground tasks propagate child
failures. For background tests, `./x test --wait ID` returns the worker's
exit code. The native integration harness captures stdout and stderr
separately, bounds captured bytes and elapsed time, and reaps timed-out children.

[Decisions](decisions/README.md) record rationale; implementation documentation stays
beside the corresponding source. [Fixtures](fixtures/README.md) retain their
licenses and pinned revisions. [Benchmarks](bench/README.md) preserve raw samples;
[remote validation](remote_development.md) describes the CI and Testbox workflow.

## Test modules

Dune silently leaves out a test module that no root of its stanza reaches.
`./x check` and `dune build @lint` reject such a module. Register its cases
from the root, directly or through another test module. Run
`opam exec --switch=. -- dune exec .x/verify/verify.exe -- test-modules` for
the audit alone.

## Source size

Keep handwritten source files within 666 physical lines, including tests,
proofs, build rules and runnable examples. Blank lines count. A final line
without a newline also counts. Generated files, external fixtures, data and
documentation are outside this check.

Run `opam exec --switch=. -- dune exec .x/verify/verify.exe -- lines` at
the repository root for a strict report. It ranks files largest first and exits
with status 1 when any file exceeds the limit. `./x check` and CI apply
the same limit to every handwritten source.
