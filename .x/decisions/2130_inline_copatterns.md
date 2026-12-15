# Preserve non-eta constructor inlining through copatterns

Agda's `recordRHSToCopatterns` in `Agda.TypeChecking.RecordPatterns`
can change definitional equality. When a function returns a marked
non-eta record constructor, the projections must still compute, but
the function itself must stay stuck on an unprojected call. Keep the
function's original body if the function itself has explicit INLINE,
as in `Agda.TypeChecking.Rules.Def`.

Translate a single checked constructor body over leading binders when
all fields are variables or literals. These fields introduce no calls
for the termination checker and no new coverage obligations. Open the
function's result type while the enclosing copatterns are installed.
In the upstream `IApplyRecConstrInline` example, a sibling projection
has to reduce before the record family is known.

Instantiate each projection's type with the record parameters and
the checked constructor value. This also specializes dependencies on
earlier fields. Close each auxiliary over the same telescope and install
a copattern leaf using its identifier. Charge the repeated telescope
and parameter work to the existing budget. Report `InlineNoExactSplit`
through the warning machinery when translation changes equality.

Splits, recursive calls and nested constructors need more general
translation. Keep the conservative refusal for these forms and for
unresolved result types. See the
[controls and measurements](../bench/history/2026_12_16_inline_copatterns/README.md).
