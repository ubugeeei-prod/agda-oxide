# Retry a closed notation after a stranded prefix

The integer syntax in equality's `Groupoid.agda:280` contains
`p ^ Int.+ m +-[1+ n ]`. The right-associative operator and the
qualified prefix constructor have level 8. A closed notation also
starts with the same qualified part. Trying the prefix first consumes
`m`, leaving a delimiter that cannot continue the expression.

In the resolver's right form, fail that prefix attempt if its next
part cannot begin any continuation with a left operand. Preserve the
delimiter expected by an enclosing hole. The existing tighter-expression
alternative can then try closed forms, checking every remaining part
against the original qualification. The candidate scan charges the
same step budget as the surrounding attempts and allocates no extra
candidate lists.

Native tests cover both qualified and ordinary delimiters, a missing
terminator, an unqualified part from another scope, an enclosing
delimiter and a following lower-precedence infix. The colocated Agda
laws distinguish a closed expression and the short prefix by their
results. They exercise the grammar but do not establish completeness
of the resolver. Spellings shared by several complete operator readings
remain subject to the existing ambiguity checks.

[Verification and costs](../bench/history/2026_12_16_closed_prefix_choice/README.md)
