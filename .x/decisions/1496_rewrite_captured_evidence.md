# 1496. Transport captured evidence through a local rewrite

PLFA's `Soundness` captures a proof from a rewritten outer clause in a
local `where` function. The capture has type `P (lookup x x)` in the
reduced example. The local function rewrites `lookup x x ≡ high` and
uses that proof to establish `P high` in its positive with-clause.

When a rewrite abstracts an occurrence in a captured binder's type,
close the generated helper before that binder. Its telescope then has
the evidence and its following dependencies available for abstraction.
The helper takes the original argument and equality proof, checks the
generalized telescope, and matches the equation with `refl`. Record
the transported captures in the helper's source scope so a later
ordinary with-expression still rejects a split on an enclosing variable.

The [regression](../../agda-oxide/semantics/elab/abstraction_test.ml)
checks both results of the local function. Agda 2.8.0 with
`--safe --without-K --double-check` accepts the positive and rejects the
same three negative cases as Ag2O. The negatives omit the rewrite, use a
proof about a different value, or try to split a captured variable.
[Replay and timings](../bench/history/2026_12_15_rewrite_captured_evidence/README.md)
record the recovered module and the performance controls.
