# Pass irrelevant arguments to natural helpers as placeholders

The standard library's `_/_` and `_%_` take an irrelevant instance
argument, `.{{_ : NonZero divisor}}`. The [unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml)
admitted only helpers whose arguments were all explicit naturals, so
`1000 / suc n` was refused even though the wrapper only calls the
`div-helper` builtin that [decision 1290](1290_literal_division.md)
admitted.

Admit a non-recursive helper whose binders are explicit naturals or
irrelevant binders of any type, with a natural result. Agda forbids any
relevant use of an irrelevant variable, so its value cannot affect the
result. The caller charges one visit for each such argument and binds
the literal zero instead of reading the term. The admission keeps the
existing checks: a checked function with a case tree, no builtin and
no active rewrite rules on its head.

The wrapper's zero branch splits the irrelevant instance into a record
whose only branch has no clause. A split without any present branch,
and `Unreachable`, cannot return a value. Lower either as an addition
that always exceeds the natural range. If an inconsistent context ever
selected it at runtime, both backends would report an out-of-range
result, never a value. In an unselected arm the failure is discarded
like any other.

Recursive helpers with irrelevant binders remain refused, because their
loop state assumes only natural arguments.

## Evidence and scope

[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) and a
[command test](../../agda-oxide/bin/agx_test.ml) use a transcription of
`NonZero`, `_/_` and `_%_`, including the absurd branch. A C host
compares the linked object with `1000000 / (n + 1)` over 100,001
inputs. The standard library at `2a5a0dec` (v2.4) also runs through
`ag2o run --include` and `ag2o build --include`. The
[measurements](../bench/history/2026_12_14_division_wrappers/README.md)
compare the wrappers with direct builtin calls.
