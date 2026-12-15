# 1727. Short qualifiers for clauses, constraints and datatypes

Keep the [colocated names](1802_colocated_module_names.md). Use short
aliases for repeated operations from the same source. For example,
`Group` and `Terms` in call analysis denote `Termination_group` and
`Termination_terms`. `SizeChange` keeps both words of the library name.
Leave single uses and public re-exports explicit. Bind aliases inside a
function when a top-level binding would add a public module.

Annotate the receiver once where field access needs disambiguation.
For example, the typed problem and row in literal splitting expose
`p.rows` and `row.active`. Retain the order of the projections in
termination analysis. Destructuring those records in patterns instead
changed the emitted code.

## Verification

Compare both builds at `f6d86b62c` on macOS arm64 with the pinned
OxCaml switch. All 810 named cases in the 20 focused test executables
passed before and after. The 15 public library signatures printed from
the compiled interfaces matched. Only four private helpers of the
termination library gained module aliases in their inferred signatures.

The `otool -s __TEXT __text` dumps matched byte for byte across all 61
objects, including Dune's alias modules. This compares instructions
before linking. It makes no claim about wall time.
