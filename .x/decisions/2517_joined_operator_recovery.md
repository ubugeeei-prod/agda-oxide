# Use joined delimiters to recover a shared operator opening

Mint uses `unbox∙` both for a constructor and for the opening
of a judgment. In a section the two remaining delimiters occur in
one token. Include its candidate notations in the same bounded retry
as separate parts. Retain the initial name reading for a standalone
constructor and require a unique complete parse.

Agda 2.8.0 with double checking accepts the reduced section. The
native test also checks the constructor and a missing operand. The
pinned Mint/Completeness/Box module now checks 390 definitions.

See the [control measurements](../bench/history/2026_12_18_joined_operator_recovery/README.md).
