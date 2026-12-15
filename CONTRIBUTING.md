# Contributing

Issues and pull requests are closed. Please use [GitHub Discussions](https://github.com/ubugeeei-prod/agda-oxide/discussions)
for questions, ideas and bug reports. To join development, contact
[@ubugeeei](https://github.com/ubugeeei).

We practice [Agentic Trunk Based Development](https://ag2o.dev/docs/#agentic-trunk-based-development).
Developers work in parallel with AI agents and push small, tested changes directly
to `main`. If two changes conflict, have your agent reconcile them and run the
affected tests. Follow CI and fix any regression in a small follow-up commit.

## Development setup

Run `./x setup` from the repository root to initialize the pinned development
environment. See the [development setup](README.md#development) and
[task reference](.x/README.md) for prerequisites and commands.

## Updating an existing checkout after the rename

Keep your checkout directory and local opam switch. Run `git remote -v` to
find the remote for `ubugeeei-prod`. If `origin` points to your fork, leave it
alone and substitute the project's remote name (usually `upstream`) below.
For an HTTPS checkout with the project at `origin`, run

```sh
git remote set-url origin https://github.com/ubugeeei-prod/agda-oxide.git
git fetch origin main
```

For SSH, use `git@github.com:ubugeeei-prod/agda-oxide.git` as the URL.
After updating your branch, change local build scripts to use
`agda-oxide/bin/ag2o.exe` as the Dune target. Run `ag2o check FILE` to
check a source file. Existing scripts can keep using the `agx` alias.

Update bookmarks for the [site](https://ag2o.dev/)
and [Playground](https://ag2o.dev/playground/).
GitHub Pages does not redirect the previous project URLs.

## Verification

| Command | When to use it |
| --- | --- |
| `./x check` | Run the workspace audits and verify your changes. Dune reruns native tests whose dependencies changed, and the upstream Agda phase reuses proofs with matching inputs. |
| `./x test` | Start the native test graph in the background on Unix. Use `./x test --status` for progress and `./x test --wait` for the verdict. |
| `./x test --foreground` | Run the same tests and return their exit code directly. |
| `./x check --full` | Rerun every native test and upstream Agda proof and write a full verification report. |
| `./x check --full --no-cache` | Reproduce CI verification locally. This also bypasses Agda proof stamps and Dune's shared build cache. |

Full verification uses Dune's `--force` for test actions and reuses unchanged
compilation artifacts in the local build directory. When adding a test that
reads files, declare its inputs in Dune, including files reached through fixture
imports. In the pinned development environment, `dune build @lint` runs the
production I/O boundary audit and `dune build @@self` runs the Ag2O checks of
colocated Agda specifications and their smoke fixtures.
See the [incremental verification decision](.x/decisions/0343_run_development_checks_incrementally.md)
for the implementation and measurements.
