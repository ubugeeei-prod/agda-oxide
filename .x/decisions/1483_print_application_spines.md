# 1483 Decompose an application once during printing

Recover the head and arguments with one `Term.spine_view` call at each
application the printer visits. Use its result to detect primitive path
applications and named metavariables, or to print the ordinary
application. The path branch drops its four implicit arguments by
matching the shared list. Partial paths, saturated paths, named
metavariables, mixfix notation, and the output limit retain their
existing behavior.

The [paired measurements](../bench/history/2026_12_15_print_application_spines/README.md)
show lower managed allocation for every application workload and no
allocation change on the closed-sort control. The native LSP transcript
and checker diagnostic controls agree byte for byte. The executable tests
cover dropped path arguments and grouping as well as the existing
truncation boundary.

The full proof inventory passed with the pinned Agda 2.8.0, covering
184 safe specifications, 73 library modules, and 6 foreign modules.
