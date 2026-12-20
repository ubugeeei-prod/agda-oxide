# 2998. Recognize grouped operands without an extra walk

The [pair pattern probe](2992_pair_pattern_domain.md) was walking
into ordinary grouped applications even when the first operand
could never be a pattern binder. Match one layer of grouping
directly. Charge every recursive descent through additional
parentheses. This preserves the existing budget for a rigid
partial call and retains the limit on deeply nested groups.

Keep the original upper and lower boundary assertions intact.
Do other operand probes repeat shallow syntax walks? See the
[measurements](../bench/history/2026_12_21_grouped_operands/README.md).
