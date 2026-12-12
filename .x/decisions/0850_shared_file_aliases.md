# Share a file's qualified view across direct imports

At standard library revision `2a5a0dec0`, `Data.Fin.Induction` opens
`Data.Nat.Properties` with a short selection, then imports it again as
`ℕ` using only `<-cmp`. Agda 2.8.0 can still see `ℕ.∸-monoʳ-<` at 88:47.
At `dd2d1c5d`, agx incorrectly treated the last filter as the entire view.

Store one qualified view per file in the source's existing alias table.
An opening restores the exported view. Each plain import adds its selection
to the current view. The ordinary overlay keeps incompatible renamings
ambiguous, even across another import. Validate the directive independently
and pass only its selection to the unqualified opening. A selection without
renaming cannot add anything to a complete view, so reuse the scope and
alias list in that case. On changes, revisit only this file's paths, charge
their components to the checker and replace only paths still bound directly
to that view. A new alias can share its spelling with an unrelated module.

The standard library module now passes with 42 definitions. Upstream and
agx agree on reduced cases for two filtered imports, a later hidden name
retained by an earlier opening, a shared alias, and a conflicting renaming.
Omitted unqualified names, private names and names selected by neither
import remain unavailable. The safe `imports.agda` lemmas show retention
and addition for compatible unrenamed name sets. They abstract from the
runtime maps and alias identity.

The table still covers direct source-level imports without module
arguments. A combined path is not rewritten later. An import inside a
nested module can affect later qualified visibility upstream, which
agx still misses when leaving that module.

[Paired direct import measurements](../bench/history/2026_12_12_shared_file_aliases/README.md)
