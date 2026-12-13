# Explicit imports in maintained sources

A reader should be able to trace an identifier to its defining module.
Qualify uses or select the specific bindings needed. An Agda `using`
list limits the imported namespace, including when paired with `renaming`.
Keep OxCaml tuple selections such as `let a, b = Module.(a, b)` small
and qualify calls where inlining or representation matters.

The first pass narrows imports in 47 Agda files. The changed sources
passed upstream double checking and all 139 specifications passed
the four local checks. Fewer names can appear in a checked environment
when unused aliases disappear.

This is a repository convention. Users can still check modules that
open namespaces. Keep the pinned projects and examples testing those
language features intact.
