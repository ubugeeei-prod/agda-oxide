# Let a qualified section select its own delimiters

[Graded Type Theory](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Typed/Decidable/Internal/Substitution/Primitive.agda#L125)
uses `PE.cong U._[ ⌜ σ ⌝ˢ _ ] (⌜toSubst⌝ˢ x)`. The leading underscore
belongs to the section. The underscore inside the brackets is still
an inference problem. The checker previously required sections qualified
by a module name to have a single name part.

Resolve the opening in the specified scope. Share its spelling lookup
between the delimiter collection and the token classifier. Keep the
scope selection on a distinct [token](../../lib/mixfix/mixfix.mli)
so both closed and prefix sections match later plain parts by spelling.
This follows the rule already used for qualified operators. Only the
first part can be qualified. A trailing open hole on a qualified
single-part operator still works. Preserve the priority of complete
names, the exclusion of syntax declarations and the constructor-only
pattern grammar.

[Seven small examples](../../agda-oxide/semantics/elab/notations/operators_test.ml)
agree with Agda 2.8.0 under `--double-check`. They distinguish two
operators with the same opening by their closing delimiters. A missing
or requalified delimiter, an absent qualifier outside the module and
a different computed result all fail. The related spelling
`U.[_]₀` with an internal hole still fails in Untyped.Erased at 325:91.
See [measurements and package checks](../bench/history/2026_12_15_qualified_sections/README.md).
