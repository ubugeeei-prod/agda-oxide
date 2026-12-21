# 3362. Seal a pattern lambda with its nonterminating owner

An extended lambda gets a private function. When the enclosing
body is explicitly nonterminating, leaving its helper reducible
causes an unintended mixed group. Only withhold a fresh checked
function tree in an ordinary nested body after definition checking.
Exclude shadowing, generalization, quoted patterns, constants and
builtins. Keep independent mixed groups unsupported.

Can more general local bindings carry the same ownership evidence? See the
[measurements](../bench/history/2026_12_21_sealed_pattern_lambda/README.md).
