# 2152. Check value renamings in record opens

Cubical Mini's `Foundations/Notation/Equivalence/Biinv.agda` opens
an applied record module and renames two fields before exporting them.
At f49c83dc the warning pass refused `ClashesViaRenaming` at line 34
before checking that selection.

An open or opened import in a record reaches the same
`Imports.apply_directive` path as a direct declaration. Its
`Imports.select` compares the renamed exports with the retained names
and companion modules. Reuse the ordinary check for such a value-only
selection. Continue to treat explicit module selections in using and
renaming lists as undecided. Tie each decision to its own directive.
A later clash still raises a warning, fatal under `-Werror`.

Agda 2.8.0 checked the original module with `--no-default-libraries
--ignore-interfaces`. Reference, cached, native and projection checks
each accepted all 27 definitions with the pinned include root, one job,
default limits and the original library options.

All four modes and upstream `--double-check` agreed on ordinary, swapped,
hidden and selected value renamings. They also rejected retained name
and companion module clashes, clashes in later opens and opened imports,
a missing source, and duplicate targets. A separate explicit module
rename accepted upstream remains unsupported locally. The projection
equations in `warning_triggers.agda` checked in all four modes and
upstream. Lint and the check, warning trigger, import and pragma suites
passed. The [selection control](../bench/history/2026_12_16_record_open_renaming/README.md)
compares equivalent successful runs.
