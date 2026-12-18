# Quoting a nested proof macro

In `fast-diff`, a proof computed by one tactic becomes part of the
operand quoted for a second tactic. Give pending obligations a
nonfinal settlement pass before quotation outside trials and operand
capture. An unsolved metavariable still prevents quoting the proof.

Recognize a macro with arguments on the right of infix application
as a proof operand. Match its own token. This lets the constant
result family constrain the equality endpoints before the macro runs.

Agda 2.8.0 with double checking and Ag2O accept a reduced application
through equality erasure. The executable suite rejects the false
equality. The first 26 lines of Numeric.Nat.Properties with only the
module header changed pass double checking. All four Ag2O modes give
the same result for five definitions. The complete file still stops
at a tactic passed to a local variable at line 43.

See the [control measurements](../bench/history/2026_12_18_nested_macro_operands/README.md).
