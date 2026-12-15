# Read fixture gitlinks from one index snapshot

The fixture audit runs during verification before Agda checks the
specifications. Each fixture used to start a Git process to read its
gitlink from the same superproject index. Read the listed fixture entries
together when the audit first needs a gitlink. Git's NUL-delimited stage
output preserves the full path, and the verifier still checks the
expected mode and object ID for each fixture.
[Git index listing format](https://git-scm.com/docs/git-ls-files#_output).

The batch uses bounded command capture and retains its log. Each fixture
still checks its checkout revision, tracked and untracked files, notice
hashes, entrypoints, coverage roots, and file-level license markers.

## Measurement

Run the ordinary `verify fixtures` entry point with pinned OxCaml
5.4.0+ox on an Apple M5 Pro, using the same hydrated checkout of
`525ce8cc0` and all 52 fixture revisions. The table follows sample order.
Both versions reported the same 52 verified fixtures. The batch replaced
52 superproject index queries with one. The other 265 fixture commands
were unchanged.

| Index reads | Wall (s) | User (s) | System (s) |
| --- | ---: | ---: | ---: |
| Per fixture | 6.18 | 1.41 | 2.45 |
| One batch | 3.29 | 1.13 | 1.67 |
| One batch | 4.79 | 1.39 | 2.30 |
| Per fixture | 6.82 | 1.72 | 2.68 |

The samples measure the fixture audit in isolation. One normal
incremental `nix run .#x check` before the change spent 9.89 s in the
whole workspace audit while native build and test work overlapped it.

In a disposable superproject, both verifier binaries accepted two
correctly indexed fixtures. Changing one fixture's staged object ID,
removing its gitlink, and replacing it with a regular-file entry each
produced the same failure message and exit status.
