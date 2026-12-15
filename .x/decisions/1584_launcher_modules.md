# 1584. Build the two task modules directly for Nix runs

The launcher reached 898 lines. Move supervision and receipt observation to
`test_run.ml`. The caller owns output policy and maps the observed code to
its process exit. The wrappers compare both timestamps before using the
local binary. The interpreter entry loads both modules and stays in system
mode. The safe model describes the priority of a published result over a
still-held lock. Process tests cover observation and failure propagation.

The app now depends on just the two sources and compiles with ocamlopt,
Unix and the Nix C toolchain. Keep the Dune package for `nix build .#x`.
A launcher test edit alone no longer invalidates the Nix app.

On aarch64-darwin with dependencies cached, three paired fresh derivations
of the original single-module launcher gave these wall times in seconds
for `nix run .#x -- --plan test`. Each pair used a fresh source comment,
alternating order. The plans matched.

| Pair | Dune package | Direct compilation |
| --- | ---: | ---: |
| 1 | 2.93 | 1.98 |
| 2 | 2.66 | 2.01 |
| 3 | 2.47 | 2.26 |

The final two-module app took 3.92 s including a rebuild to report the
run ID on a dirty checkout. The incremental graph ran 8,402 tests across
5,115 groups in 148.61 s. A subsequent warm start took 2.29 s and its
native targets were current in 6.30 s. During heavy parallel compilation
a duplicate Nix invocation took 14.71 s and reused the original ID.
Nix status took 7.75 s under load and 1.66 s on the warm retry. The
local binary returned status in 0.04 s under load. Nix startup precedes
the launch handshake and can still exceed the five-second target.

The Nix package built and matched the app plan. All three app systems
evaluated. The 27 launcher cases passed, including stale source selection,
missing receipts, bounded output and native exit 37. The interpreter
also launched the mock native graph and propagated 37 via `--wait`.
Agda 2.8.0 and all four Ag2O modes checked the observation model.
PowerShell and Linux execution remain outside these local measurements.
