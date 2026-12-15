# Share constructor marks between direct and qualified names

The INLINE branch of Agda's `TypeChecking.Rules.Decl` uses
`copatternMatchingAllowed` on the resolved constructor. Use the same
eligibility test in Ag2O for a unique, unfixed constructor name and
for a record's `constructor` alias. The spelling must not affect which
mark is cleared by NOINLINE.

In particular, a non-eta record without the pattern directive can
admit copattern matching. Returning that constructor may change
definitional equality and still requires the existing checked
translation. Passing the same constructor as an argument does not
trigger that transformation. This distinction matters for the
higher-order definition in Kitcat's `Core.Trait.Effect`.

Issue UselessPragma for a data constructor or a non-eta record that
allows constructor pattern matching. Coinductive constructors still
need guardedness analysis. Keep unresolved and overloaded cases
outside this change.

See the [evidence and measurements](../bench/history/2026_12_16_named_inline_records/README.md).
