# Blakers–Massey connectivity theorem

The original `Cubical/Homotopy/BlakersMassey.agda` checked with 368
definitions. It previously exhausted the checking budget. Adding it to
the [previous 792 files](../2026_12_14_forced_index/checked.txt) gives
[793 of 1,257](checked.txt) at Cubical f92da774 (63.09%).

The [33 probes](probes.tsv) cover the uncounted files whose direct
local imports already passed. We verified the package flags and 1,257
source files against the Git revision. The survey used 79203728 with up
to two processes at a time and an external deadline of 65 seconds per
file. Run `ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/FILE`.
One file passed, 19 failed typing, nine exhausted the checker budget,
one exceeded the literal range and three reached the deadline. The log
abbreviates long diagnostics. The other 432 files had an uncounted import.

The [four modes](modes.tsv) matched byte for byte when checking the new
file separately under `--eval-mode reference|cached|native|projection`.
The default check passed again at 48b4219d. Agda 2.8.0 accepted the
module with `--no-default-libraries` and the original library flags.
The separate stricter `--double-check` run stops in the upstream
dependency `Cubical/Foundations/Prelude.agda` at 588:39 with
`ShouldBePath`. The inventory measures normal package checking.
