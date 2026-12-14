# Check module names against containing include directories

A matching [path suffix](0460_module_names_match_files.md) still lets a
top-level name shadow the intended file in an include directory.
In IAL, checking `cruft/int.agda` under the project root used to admit
a second module named `int`. Agda 2.8.0 finds the root file instead.
It also rejects `cruft/int-tests.agda`, which has no root counterpart.

For `--no-libraries` with explicit include directories, if at least
one contains the source file, require one of the directories to match
the root derived from the module header. Resolve directory aliases at
the process boundary. Compare whole components, accept any matching
root and keep unrelated paths available for imports. The selected
module still goes through ordinary parsing, name and import checks.

Preserve the inferred root for standard input and when no explicit
directory contains the input. The latter differs from Agda's exclusive
include path. It supports commands that add a shared prelude to
otherwise independent sources. Library-based resolution is unchanged.
Both bad paths receive a name mismatch. Distinguishing a shadowing
file from a missing one and detecting ambiguity across roots remain open.

[CLI tests](../../agda-oxide/bin/agx_test.ml) exercise named, anonymous
and headerless inputs, overlapping includes and unrelated siblings.
Agda rejected the anonymous and headerless examples under the outer
root and accepted both with the immediate parent. The guarded replay
of all 482 explicit-path inputs agreed on the 87 successes and removed
exactly the two false positives. [Measurements](../bench/history/2026_12_15_explicit_roots/README.md#explicit-include-root-check)
show the extra cost on valid inputs.
