# 1486 Keep prefix lookahead within the byte budget

Resolve a column or line start using only the source prefix covered by its
budget. When the last available bytes could start a longer UTF-8 scalar or
CRLF, return the budget result until there is enough evidence to decide.
A sequence already shown to be malformed consumes one recovery byte.
The known end of the source still decides cases where no more bytes exist.

The bounded decoder uses the RFC 3629 continuation constraints. The
byte-class model proves that a decided continuation check agrees with
every extension. Native tests cover the range restrictions and line
endings. Indexed queries and complete-source decoding retain their
existing contracts. [UTF-8 syntax](https://datatracker.ietf.org/doc/html/rfc3629#section-4)

The line lookup reuses the bounded CR/LF search and the column lookup skips
complete printable ASCII runs. Direct workers consume the available prefix
without allocating closures. The [paired measurements](../bench/history/2026_12_15_text_prefix_budget/README.md)
show the same offsets on every control, including a scalar ending exactly
at the budget. The UTF-8 and index suites, LSP suites, lint, and the
Agda 2.8.0 proof inventory pass.
