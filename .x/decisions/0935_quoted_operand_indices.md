# Check variable indices in quoted TC operands

Exercise [operand reflection](../../agda-oxide/semantics/elab/reflection/quotation.ml)
by inspecting the term produced by `quoteTC` before unifying the hole.
Equal types make a misplaced reference easy to miss. The [quotation
tests](../../agda-oxide/semantics/elab/reflection/quotation_test.ml) match the
indices of both arguments to addition.

Inside `f a b`, quoting `λ x y → x + a` gives the context `y, x, b, a`
in de Bruijn order. The two indices must be 1 and 3. The unquote hole
occupies no position. A second case returns `λ z → z + a` through
`returnTC` and quotes the result under a new binder `x`. The context is
now `z, x, b, a`. The inner reference stays at 0 while the outer one
shifts to 3. Replacing `a` with `b` changes just the latter index to 2.

Agda 2.8.0 and agx at `3e7e3441` agreed on all eleven examples. Six
matched the expected shape and five reported the test's `wrong index`
diagnostic. The native quotation suite passed all 14 named cases.

## Bounded mutation check

Use `Mutate.sites ~first:1` on `quotation.ml`, retain lines 569–637 of
`reflect_operand` and pass only these sites to `Mutate.instrument`.
Build `quotation_test.exe` in the project mutation mirror using
`Mirror.synchronize` and `Mirror.build`. Run that executable once with
`AGX_MUTANT` unset and then once per site, with a five-second limit.
Both controls passed. This check excludes the metaprogram suite and
all mutation sites outside the selected function.

| Quotation cases | Sites | Detected | Survived | Timed out | Excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| 11 | 30 | 0 | 30 | 0 | 0 |
| 14 | 30 | 24 | 6 | 0 | 0 |

Of the detected changes, 22 failed assertions and two produced invalid
list lookups (138 and 147). The surviving sites skip budget ticks
(129, 134, 139), change depth accounting (140, 150) or enable readback
during instantiation (155). The examples do not establish budget bounds.

## Open differences

Two additional probes at this revision remain outside the assertions.
Agda contracts the returned lambda in `λ z → a + z` before quotation
under `x`. It exposes a partial application of addition with index 2.
agx retains both lambdas with indices 3 and 0. Also, passing `a` through
a helper `capture z = quoteTC (λ (x : ℕ) → z)` exposes index 2 in Agda.
agx withholds that reflection, including with the helper inlined as a
lambda application. Resolving those differences requires separate work
on operand capture and representation.
