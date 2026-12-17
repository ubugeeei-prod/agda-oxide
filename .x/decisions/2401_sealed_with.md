# Preserve NON_TERMINATING across with abstraction

Cedille's rename.agda marks a recursive function whose clauses use
nested with expressions. Its generated helpers were transparent and
group closure rejected them as a mix of sealed and ordinary definitions.

Give the auxiliary the parent's non-terminating seal at creation, before
checking branches. Nested helpers inherit it in turn. Installation saves
each tree in its own seal. Conversion sees none of these trees. Keep the
existing refusal for unrelated definitions, including user-written
where helpers, and the existing safe mode prohibition.

Agda 2.8.0 and Ag2O both accept a marked nested split recurring at
a larger argument and reject reflexivity from a marked constant split
to zero. The [executable checks](../../agda-oxide/semantics/elab/declarations/pragmas_checking_options_test.ml)
also reject the unmarked loop, an ill-typed branch, an unresolved branch
and safe mode use. No divergent program was run. See the
[control measurements](../bench/history/2026_12_17_sealed_with/README.md).
