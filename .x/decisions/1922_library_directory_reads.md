# 1922. Share parent directory listings during a single root check

The CLI remembers library owners by starting directory. Two imports
in different directories can still enumerate the same parents all
the way to the filesystem root. A fresh source check spends time
on these calls even when no project file exists.

Keep 128 direct-mapped entries with the root's existing library
state. Match the full path before reuse. Collisions force a new
read. Store only successful directory listings. The resolver still
computes the distance to the owner for each source, checks for
ambiguity and applies that library's flags. The next root starts
with empty entries, so a previous check cannot hide config changes.
As for parsed library files, the CLI assumes a stable input tree
while checking one root.

The portable test reader sees one listing of the shared parent
per check and none with library discovery disabled. The failing
safe-mode import still fails in both independent checks. The
[paired measurements](../bench/history/2026_12_15_library_directory_reads/README.md)
cover both extracted source trees and full checkouts. All 111 CLI
cases passed in the release profile, along with the I/O and line audits.
