# Keep applied families in projected lambda signatures

In Locales.LawsonLocale.CompactElementsOfPoint the family
comprehension binds a pair (i , _). Registering the projection i
as a local definition read its type back in full. The type was a
retained application with four arguments. Expanding it repeatedly
opened the domain and its proofs before the body used the index.

Use the same scoped readback as for a let signature when a
projected lambda binder has an applied, completed, unsealed
type family under lossy inference. Preserve the head and the
arguments. An argument outside the telescope restarts ordinary
readback. Leave other binders, trials, capture, rewriting, path,
line and endpoint checking on their existing routes. The body
still has to check at the dependent result.

The colocated Agda specification relates the named index and
its evidence to the two projections for an arbitrary family.
The four-mode unit test checks the retained syntax, incomplete
and sealed heads, an escaping argument, endpoint reading and
unique inference. In a separate source replay Agda 2.8.0 and
all four modes accepted the projection at its actual index and
rejected both a fixed index and an unresolved goal. The native
suites passed 24 binder cases, the implicit argument differential
and 234 expression cases.

The incremental check passed 8,843 native tests and 480 specifications.
Equality's Parametrised.Tests and Propositional checked 280 and 236
definitions.

With one job, reference evaluation and `OCAMLRUNPARAM=o=25`,
the external guard stopped the previous build after a sample
of 3,700,752 KiB above its 1,850,000 KiB threshold. The run
used 46.31 user seconds and gave no verdict. The new release
checked all 813 definitions in 8.12 user seconds at 326,909,952 bytes peak RSS.
After integrating the inferred type extraction in b6f85a286 and
the test registration in [3712](3712_inferred_types_test.md),
the workspace passed 8,844 native tests and 481 specifications.
All four release modes still checked 813 definitions. The
performance comparisons above and in the controls isolate the
binder change before integration. Track coverage separately.
Which importing roots also finish?

See the [control measurements](../bench/history/2026_12_23_binder_projection/README.md).
