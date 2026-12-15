# Return a handle to the native test run

The owner requested progress and a tracking location within five seconds,
with the verdict available when the complete native graph finishes.
At `19926b81b` a changed checkout took 199.59 seconds for
`nix run .#x test`, including 152.73 seconds of native work. A warm
repeat took 8.14 seconds with no test actions. The first run also reported
a busy Nix evaluation cache.

On Unix, start the existing incremental test command in a separate session
before entering the development shell or waiting for the worktree. Print the
run ID, progress log and observer commands after spawning the foreground
worker. Keep the foreground path for explicit verification flags, scripts,
Windows and snapshot collection. The check and CI commands are unchanged.

Serialize publication of a run ID separately from the long-lived active
lock. Hold the latter through the atomic write of the final exit code.
The two-second handshake budget starts inside the launcher. Initial Nix
evaluation, fetching the toolchain or rebuilding the launcher can take
longer. A launcher timeout reports unconfirmed dispatch. An abandoned run
without a final record is an error. A duplicate launch follows the active
run, so edits made after dispatch can require a subsequent invocation.

An initial implementation on a hydrated macOS worktree at `fabdf2cfa`
returned the ID in 0.72 seconds including Nix with the launcher already
built. The native phase passed 8,010 cases across 5,162 groups in 141.04
seconds. A duplicate returned in 1.20 seconds. These are separate
observations on a shared host with different changed inputs.

After hardening startup, eight concurrent launches with the worktree
lock held and standard input and error closed produced one worker and
seven references to the same run. Status returned 3 while waiting.
The mock verifier build succeeded, its native command failed with 37
and the waiter returned 37. The launcher tests also cover missing and
malformed results, explicit IDs and old results after a new launch.
