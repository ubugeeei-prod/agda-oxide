# 1800. Use short domain names in kernel expressions

Keep the source stems used by Dune, test inventory, and Agda. Use short
module names within each domain, and PascalCase when a name has more
than one word. For example, a conversion rule calls Spines.same_captures
or ProjectedSystems.unify_glue.
Type an engine parameter once so that 89 field reads can use expressions
such as engine.unify directly. Use a function-local module binding for
a repeated name that belongs to one function.

Eval and Unify have inferred interfaces. A file-level alias in a helper
can surface through include. Make the groups explicit on Eval and Unify
(22 and 15 module aliases respectively). Put the level-order include
with the other imports so that the dispatcher's aliases are unambiguous.
Keep the compatibility Core namespace flat. In particular, neither of
the two unrelated Faces modules should shadow the other in Core.
Destructive module substitution on a strengthened signature keeps the
original type identities. A compiler probe rejected the corresponding
unstrengthened signature.

On a081e58c4, reading the compiled interfaces with Cmi_format found
the same 1,238 exported entries by name and kind in Core. Existing
Eval and Unify bindings are retained. All five original suite traces
matched, covering 462 cases. See the [paired process measurements](../bench/history/2026_12_15_kernel_qualifiers/README.md).
The directory move is independent of these source edits.
