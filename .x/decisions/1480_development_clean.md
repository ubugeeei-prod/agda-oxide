# Clean workspace build outputs through Dune

`x clean` delegates to the workspace's pinned Dune in the local opam switch.
Dune owns the build directory and promoted build files. Delegation uses the
same workspace discovery and build-directory selection as `x build`.
`x --plan clean` exposes the action without running it.

The Windows entrypoint takes its bootstrap path for cleanup. That allows Dune
to remove the build directory while the task runner is executing.

A scratch workspace verified cleanup of the default directory and a directory
selected with `DUNE_BUILD_DIR`. Its Agda source and retained development log
were present after both calls.
