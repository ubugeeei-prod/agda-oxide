# Divide by a literal in natural functions

The [unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml) refused every call
to `div-helper` and `mod-helper`, the `NATDIVSUCAUX` and `NATMODSUCAUX`
builtins from `Agda.Builtin.Nat`. A copy of their clauses without the
pragma compiled as a tail loop. That loop takes one step per unit of
the dividend and fails beyond 4,096 steps per input.

Lower a saturated call to either checked builtin whose divisor argument
m is a literal. The checker verifies the defining equations of both
builtins, as it does for addition and subtraction, and both backends
refuse heads with active rewrite rules. The lowering uses the closed
forms that the kernel evaluator already applies to literals.

| Call | Lowering |
| --- | --- |
| `div-helper k m n m` | k + n / (m + 1) |
| `mod-helper 0 m n m` | n mod (m + 1) |
| `div-helper k m n j` | if n ∸ j = 0 then k, else k + suc ((n ∸ j − 1) / (m + 1)) |
| `mod-helper k m n j` | if n ∸ j = 0 then k + n, else (n ∸ j − 1) mod (m + 1) |

The general forms reuse the existing natural split, so only the
selected arm can report an overflowing sum. The quotient of a dividend
is at most the dividend, so its successor fits in an internal index sum.
For m = 2⁶² − 1 the divisor exceeds every representable natural. The
quotient is then the literal zero and the remainder is the dividend.
Division spends no recursion steps.

## Why the divisor must be a literal

Cranelift lowers a division by a runtime value with a zero test that
records a trap site, even if the divisor is provably nonzero. Executable
unary mappings forbid trap sites, because a trap would terminate the
host process. A constant divisor compiles to a multiply-high by a magic
number and a multiply-subtract, with no trap site. The new `Cranelift`
operations `Unsigned_div` and `Unsigned_rem` are total: a zero divisor
gives a zero quotient and keeps the dividend. Object output therefore
cannot trap either, and `unary` keeps its existing rejection of any
trap site. A fixed loop parameter bound to a literal counts as a
literal. Any other divisor is refused before code generation.

## Evidence and scope

[Division](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves all four rows
against the builtin clauses, and that the quotient never exceeds its
dividend. It assumes that the machine returns a Euclidean quotient and
remainder for a positive divisor. It does not verify instruction
selection, the magic-number sequence or the Cranelift bridge.
Agda 2.8.0 accepted the file with `--safe --without-K --no-libraries
--double-check`. Each of the four Ag2O evaluators checked 678 definitions.
Five mutations each broke a proof in a separate copy: dropping the
successor of the quotient, returning k instead of k + n, giving the
remainder form a nonzero accumulator, adding one to the quotient bound
and dividing n ∸ j instead of its predecessor.

[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) compare 201 inputs
of fourteen calls against a direct transcription of the clauses, in both
the portable evaluator and native code. They also cover overflow on the
selected arm, the largest literal divisor and a fold dividing by a fixed
parameter. The [command test](../../agda-oxide/bin/agx_test.ml) compares
`ag2o run`, a linked executable and a C host over 100,001 inputs.
[Bridge tests](../../lib/cranelift/cranelift_test.ml) cover the zero
divisor and the refused runtime divisor. The
[measurements](../bench/history/2026_12_14_literal_division/README.md)
compare the builtin with the copied tail loops.

## Open questions

- A runtime divisor needs either a bridge rule that admits a trap site
  only behind its own nonzero guard, or a trap-free division sequence.
  Both change the native code policy and need their own decision.
- The standard library's `_/_` and `_%_` take an irrelevant instance
  argument. The unary entry admits only explicit natural arguments, so
  those wrappers are still refused.
