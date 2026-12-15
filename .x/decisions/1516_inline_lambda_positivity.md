# 1516. Follow a nullary datatype through an INLINE lambda

Agda 2.8.0 with `--safe --without-K` accepts a constructor `node : Ds → D`
when `Ds = apply (λ X → Box X) D`, `apply f x = f x` is marked INLINE and
`Box` stores its argument positively. At `5022dd6e2`, [application
forwarding](0870_inline_application_positivity.md) exposed the lambda but
scanned its operand as an argument of an unknown variable. That gave
`D` mixed polarity even when the lambda ignored it.

When forwarding exposes a lambda with a single nullary datatype operand
and no pending eta arguments, bind that operand as an alias while scanning
the body. A datatype with no parameters or indices is a closed leaf. Each
use visits just that leaf at its actual position. Charge the lambda and
each visit against the existing step budget. This neither duplicates an
argument tree nor unfolds definitions in the mutual block.

The [regressions](../../agda-oxide/semantics/elab/datatypes/positivity_test.ml)
match Agda on the box and the unused operand. Both checkers reject a
negative parameter, a repeated operand whose second use is negative,
and a use to the left of an arrow. Both reject a trailing negative
argument. In that last case Ag2O still reports the enclosing position
as a variable argument where Agda names `Pair`. General substitution for
compound operands and pending applications remains open.

## Cost and limits

The box case with the test prelude took 730 steps. With 729 steps
`Check.run` returned `Resource`. For a common accepted input, use the
same `apply`, `Box`, `D` and `Ds` without the prelude, declare an empty
`E : Set` before `D`, and set `Ds = apply (λ X → Box X) E → D`. Both
versions reported seven definitions and 72 steps.

On Darwin arm64, OxCaml 5.4.0+ox, five alternating pairs of 1,000
`Check.run` calls reused the input source after 20 warmups per process.
Allocated bytes per batch fell from 145,360,080 to 145,192,080. CPU
times in milliseconds were close and the first two pairs were slower.

| Build | Pair 1 | Pair 2 | Pair 3 | Pair 4 | Pair 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 5022dd6e2 | 38.760 | 37.637 | 38.972 | 39.006 | 39.135 |
| With aliases | 39.330 | 38.781 | 37.466 | 38.677 | 38.603 |
