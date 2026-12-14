# Check the correction of estimated division

[Decision 1306](1306_estimated_division.md) justified `Natural_div` and
`Natural_rem` with a written error bound and tests. Separate the part an
Agda proof can check from the floating-point hypothesis it relies on, and
add a structured differential test for the hypothesis.

## Proved

[Estimated natural division](../../lib/cranelift/cranelift.agda) models
the signed words of the correction as unbounded integers and the three
correction steps exactly as the bridge emits them. Write the divisor as
d = r + k + 1 for the true remainder r and let q be the true quotient.
`corrected` proves that the correction returns q and r from each of the
four estimates q − 1, q, q + 1 and q + 2, with their remainders r + d, r,
r − d and r − 2d. No other value is assumed. Agda 2.8.0 with
`--safe --without-K --double-check` and all four Ag2O evaluators
accepted the file with 68 definitions. Four mutations each broke the
proof: one negative correction instead of two, no positive correction,
an estimate three above the quotient and an estimate two below it.

## Assumed

The floating refinement places its estimate between q − 1 and q + 2.
Equivalently, its remainder lies in [−2d, 2d). Decision 1306 derives the
stronger bound −d(1 + ε) < R₁ < d(1 + ε), with ε below 5.2 × 10⁻¹³, from
binary64 conversion and division with relative error at most 2⁻⁵³.
The proof needs only ε < 1. Directed rounding at most doubles the error,
so a changed rounding mode still satisfies it. The model does not
describe binary64 arithmetic, because the builtin library has no exact
rational or real numbers to state the bound.

## Tested

A [boundary test](../../lib/cranelift/cranelift_test.ml) takes each
divisor 2ᵏ − 1, 2ᵏ and 2ᵏ + 1 below 2⁶², with 2⁶² − 2 and 2⁶² − 1,
and each quotient from the same set and zero, with the remainders 0, 1
and d − 1. It checks all 49,380 such pairs below 2⁶² against integer
division, in native code. These classes contain the extreme roundings of
the dividend, the divisor and their quotient. A constant divisor lets
Cranelift fold its conversion with the same binary64 rounding. The
existing tests cover runtime divisors on boundary words and 200,000
pseudo-random pairs.

No check runs at preparation time. A host object runs in another process,
so a check while preparing the JIT could not cover it.
