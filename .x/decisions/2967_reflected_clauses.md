# 2967. Delay reflected clauses with unresolved index types

A reflected pattern lambda has its own argument checker. Matching
a constructor against its inferred domain can fail before the result
type has fixed the index. Allow the existing delay test for that
lambda as well. Keep the checker and run it once the result is known.

Test a reflected nested case split. The complete definition computes
on both constructors. Dropping one clause or changing the expected
value must fail. Which record refinements are needed when comparing
the resulting indices? See the
[measurements](../bench/history/2026_12_21_reflected_clauses/README.md).
