# Serialize x tasks within a worktree

With pinned Dune 3.22.2, a second build can attempt to contact the first
build's RPC server. A scratch one-shot build finished successfully, and
the second invocation stayed blocked for four more seconds. Its RPC
connection retries never returned to acquiring the build-directory lock.

Acquire a process-owned advisory lock before running an x task in a
worktree. Both launchers share the lock. A waiting task reports the wait
on stderr and resumes after the previous task releases it. The operating
system releases the lock on exit. Plans skip the lock and worktrees
keep their own locks.

The launcher tests cover the wait and subsequent build. A scratch
`nix run .#x build` and a concurrent `./x build` both finished, with the
waiting local invocation reporting the active task.
