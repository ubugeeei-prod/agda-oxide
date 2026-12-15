# Compare fixture checkouts with the manifest

At `5d7bcf076`, the fixture job's manifest and clean-tree checks both passed
in a worktree with all 52 submodules uninitialized. Git skips missing
checkouts in `submodule foreach`. A clean fixture at the wrong revision also
passed because the diff compared its files with its own HEAD.

Compare the sorted path and revision pairs from the manifest with the paths
and actual HEADs reported by the top-level checkout. Sorting both lists in
the C locale ignores inventory order and preserves duplicates. A unified diff
identifies missing, extra and changed pins. Bash pipefail propagates command
errors. Keep the existing clean-tree check for edits at the right revision.
The [fixture corpus](../fixtures/README.md) excludes nested submodules.

Replaying the workflow reported all 52 missing paths. All 52 committed
gitlinks matched the manifest. A local two-submodule checkout passed with a
reversed manifest and a path containing a space. The comparison rejected a
missing checkout, a clean checkout at a different commit, a duplicate pin
and an unlisted checkout. The original diff still rejected a tracked edit.
Actionlint 1.7.12 and ShellCheck passed with the Blacksmith labels configured.

All top-level submodules currently belong to the fixture inventory. Revisit
the comparison scope if another component adds a submodule.
