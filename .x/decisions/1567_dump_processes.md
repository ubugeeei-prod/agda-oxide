# Start one snapshot runner per fixture

A trace of `nix run .#x test` at `19926b81b` recorded 4,200 invocations of
`dump_test.exe` among 5,168 processes for test rules. Each fixture already
has one sandbox and three snapshot dependencies. Start the runner once in
that sandbox and pass it all three mode and snapshot pairs.

Dune schedules fixtures in parallel. Inside a fixture the runner now checks
one mode at a time. This can delay a single fixture. Each mode still gets
a separate ag2o process, timeout, output limit, named test and snapshot.
Report each failure before continuing to the next mode and exit 2 if any
failed. The source and snapshot dependencies are unchanged.

In a disposable directory, the three snapshots for `identity.agda` passed.
Corrupting each in turn produced its own mismatch, two passing cases and
status 2. Corrupting all three reported all three mismatches and status 2.

The [dump measurements](../bench/history/2026_12_15_dump_processes/README.md)
compare the complete dump alias. How much of the launch cost overlaps
other work in the full suite depends on the Dune schedule.
