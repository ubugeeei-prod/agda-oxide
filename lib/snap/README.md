# Snapshot tests

Use `Snap.check` to compare output with a colocated file byte for byte. Store
baselines in the test suite's `.snap/` directory. Enable that hidden directory
with `(dirs :standard .snap)` and `(data_only_dirs .snap)` in Dune, and add the
baseline to the test's `deps`. Pass its path relative to the test as `file` and
its repository-relative path as `path`.

```ocaml
Snap.check ~file:".snap/rich.snap" ~path:"lib/diag/.snap/rich.snap" rendered
```

Run the ordinary test suite to check the fixtures. To update a snapshot, collect
a proposal and review it before accepting the selected path.

```sh
./x snap test @lib/diag/runtest
./x snap review lib/diag/.snap/rich.snap
./x snap accept lib/diag/.snap/rich.snap
./x test --foreground
```

The collection run fails on a mismatch and writes its proposal to the
proposal store, and the `./x snap` commands read the same store: the directory
named by `AGX_SNAP_DIR` when it is set and nonempty, relative to the workspace
root, or `.tools/snap` otherwise (`Snap.store`). A test run outside `./x snap
test` stages proposals only when `AGX_SNAP_DIR` is set; give it an absolute
path, since tests run in their own directories. Ordinary `./x test` and `./x
check` runs never stage. Use `./x snap list` to see pending paths and `./x snap reject
PATH` to remove a proposal. Acceptance checks the saved baseline against the
current file and publishes the new bytes with a same-directory rename. Keep
edits to one snapshot serialized with acceptance. The `./x snap` commands use `Snap.store`,
`Snap.pending`, `Snap.read`, `Snap.accept`, and `Snap.discard`.
