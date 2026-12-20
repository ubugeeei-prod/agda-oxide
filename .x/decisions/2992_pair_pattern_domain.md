# 2992. Infer the domain of a map with a pair pattern

A pair of maps can have an open intermediate carrier. Checking a
pattern binder against it immediately makes constructor lookup fail.
Delay the operand when its first map has an unannotated explicit
pattern and the two-field eta record exposes a function with a flexible
domain in the first component parameter. Charge parenthesis traversal
and use the normal pending operand check after later evidence arrives.
Both maps and their patterns still have to type check.

The reduced negative cases retain the field and constructor errors.
Can the following equality split refine the shorter dependent pair? See the
[measurements](../bench/history/2026_12_21_pair_pattern_domain/README.md).
