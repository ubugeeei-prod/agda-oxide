# Keep imported scope operations together

[Imports_scope](../../agda-oxide/semantics/elab/scope/imports_scope.ml) owns
scope retagging, binding identity, overloads, qualified aliases and public
openings. Keep directive validation and selection in
[Imports](../../agda-oxide/semantics/elab/scope/imports.ml), which includes the
scope operations so callers can use the existing names.

Move the scope cases to the matching test file. Register them at the
same place in the imports suite with the existing module fixture.
Keep all 42 cases in order. The longest affected source is 643 lines.
The new safe Agda model proves that transferring outer slots into
explicit parameters preserves the total width of a telescope.
The executable tests cover the scope operations and checker behavior.

[Paired measurements](../bench/history/2026_12_15_imports_scope/README.md)
use unchanged positive and negative cases, including duplicate and
ambiguous names, module identity and cyclic imports.
