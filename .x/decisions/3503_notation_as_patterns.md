# 3503. Bind an as-pattern in a syntax declaration

The binder in `∃! 𝒻⁻@(f⁻ , _) ꞉ X ─c→ Patch-𝕊 , …`
names both a map and its first projection. The parser
already preserves the name and pattern together.

Translate an as-pattern leaf in a notation binder into
the same name and pattern as a written lambda. Ordinary
lambda checking scopes the name, checks the record
constructor against its domain and binds the projections
in the body. Other operands still belong to the outer
scope. Applications in binder position still fail.

Can the same notation rule help other dependent pairs
in the remaining packages? See the
[measurements](../bench/history/2026_12_22_notation_as_patterns/README.md).
