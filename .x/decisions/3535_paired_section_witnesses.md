# Check both section witnesses before retrying record comparisons

In the proof of `I` in TypeTopology's ordinal exponentiation taboos,
an implicit level of a product section occurs beneath the same
maximum on each side. A separate product comparison has a solved
alias for that level at a record argument on one side and a rigid
level on the other. The operation can ignore the level entirely.
Matching the heads does not establish equality of the arguments.

After ordinary inference stalls in lossy mode, inspect at most 512
pending equations. Try a constant level at a fresh section variable
when one of the first 64 equations refers to that section through
the same checked builder and a solved alias. Require matching rigid
prefixes, levels and unguarded equations. Skip the trial if the call
equation already holds. Check the original join and both entire
records by conversion before committing. Ordinary retry still owns
the equations.

A first attempt advanced past 662:37 but left `I₃` open at 667:18
despite passing 8,751 native tests. Trying the exact endpoint first
left `I` open. A trace showed why. Retrying after the first assignment
moved the record witness from position 54 to 78, beyond the search
limit. Try the record comparison and an independent direct endpoint
in the same pass, rechecking each against the current assignments.
When the queue exceeds the scan limit keep only the direct search.

The four evaluators exercise both queue orders, search exhaustion,
an unused argument, conflicting results, missing witnesses, guarded
comparisons and ordinary replay.

A diagnostic replay in the pinned proof made both assignments in one
pass over 455 equations. At the next two nested record splits no
postponed equation remained.

The pinned release reference run with `OCAMLRUNPARAM=o=25` still
exhausts the checking budget. No package result changes.

See the [control measurements](../bench/history/2026_12_22_paired_section_witnesses/README.md).
