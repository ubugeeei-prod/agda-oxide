# Resolve mixfix macro heads before checking their operands

The origin attached to an operator is its first delimiter. Looking up
that token alone misses the macro declared under the whole operator
name. Resolve the selected infix entry using the existing qualification,
fixity and local shadowing rules. Send only a global registered as a
macro through the macro checker. Preserve warnings and navigation for
operator uses.

Use the same dispatch for inference and checking. Delay the call when a
hidden binder still needs insertion. The existing macro telescope then
decides which operands to quote as terms or names. The hook already
applies all remaining arguments, so it returns only the resulting term
and its type. When the session has no macros, skip the extra lookup.

[Checks and timings](../bench/history/2026_12_16_mixfix_macros/README.md)
include qualification, shadowing and a proof comparing prefix and
infix forms. Syntax plans and partial sections retain their existing
handling.
