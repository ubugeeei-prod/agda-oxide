# 1604. Return the native test verdict by default

The owner restored synchronous tests as the default. A successful handoff
to a background worker allowed the next command in a shell chain to run
before the tests finished. In one observed local run the worker took
254.14 seconds for 8,839 tests. Launch latency says nothing about suite
latency.

Both launchers now run the existing native graph in the foreground and
propagate its status. Keep the explicit --foreground spelling for existing
scripts. Display preparation before capturing a Nix environment, then
show verifier phases and native progress. The five-second feedback target
covers the launcher. Nix evaluation, downloads and building the launcher
itself can take longer.

Only an explicit test --background detaches on Unix. Strip that one flag
for the worker and preserve global flags. Status and wait retain their
run-specific semantics. Windows rejects the unsupported detached mode.

The new regression failed on the old launch status. It makes only the
native command exit 37 and verifies the same code reaches the caller for
plain test, --foreground, --full and --no-cache. It also verifies normal
success and absence of background records. Separate tests cover duplicate
detached requests, an active status, waiting and a final failure. All
28 launcher and bootstrap cases passed.
