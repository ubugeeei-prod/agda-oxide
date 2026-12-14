# Divide naturals by a runtime value from a floating estimate

[Decision 1297](1297_runtime_division.md) made runtime division
trap-free with 64 unrolled steps of restoring division. The
[natural suite](../bench/history/2026_12_14_natural_suite/README.md)
measured 205 ns per input for that program, 6.3 times the portable
evaluator, and 3.05 ms to prepare its 3,176-byte body.

The natural lowering knows more than the general operation. On the
selected path the dividend x is a natural below 2⁶², and the divisor
d = m + 1 lies in 1 to 2⁶². Add `Natural_div` and `Natural_rem` to the
bridge for that range. Both are exact there. Other operands give
unspecified words, and no operand can trap. `Unsigned_div` and
`Unsigned_rem` keep their exact results for every pair of words.

## Sequence

With u = 2⁻⁵³, every conversion and division below rounds to nearest
with relative error at most u. All the integer operations are signed
64-bit, which suffices below 2⁶³.

1. Convert x and d to doubles and divide. The result t is (x/d)θ with
   |θ − 1| < 3.0001u. Truncate it to q₀, so q₀ is in (t − 1, t].
2. Form R₀ = x − q₀d. Since |x − td| ≤ 3.0001u·x < 1,537, R₀ lies
   in [−1,537, d + 1,537]. The product q₀d is at most x(1 + 3.0001u),
   below 2⁶³.
3. Convert R₀, divide by the converted d and truncate to s. Then
   |R₀/d| < 1,538, and the floating error is below 5.2 × 10⁻¹³.
   Hence R₁ = R₀ − sd satisfies −1 − ε < R₁/d < 1 + ε for that ε,
   and the estimate q₁ = q₀ + s exceeds the true quotient by −1, 0,
   1 or 2.
4. Add d to R₁ and subtract one from q₁ while R₁ is negative, twice.
   Then subtract d and add one once if R₁ ≥ d.

Each step uses only conversions, floating division, saturating
truncation and integer arithmetic. None of them traps. A NaN or an
infinity from an operand outside the range saturates or becomes zero.

The unrolled sequence replaces about 770 Cranelift instructions with
about 30. Keep the eight-division limit of decision 1297, because each
division still occupies a fixed block of code.

## Evidence and scope

The argument above establishes exactness on the stated range. It
assumes IEEE 754 binary64 rounding to nearest for conversion and
division, which both supported targets provide. No Agda proof models
floating-point arithmetic. The [bridge tests](../../lib/cranelift/cranelift_test.ml)
compare the sequence with OCaml's division on boundary operands and on
pseudo-random pairs across the whole range. The
[natural suite](../bench/natural/README.md) compares every batch with
its reference. The [measurements](../bench/history/2026_12_14_estimated_division/README.md)
compare the two sequences on the same programs.
