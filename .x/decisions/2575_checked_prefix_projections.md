# Wait for the receiver of a checked prefix projection

In Equality's Conat, the signature of suc+∼+suc uses `force n` before
`suc n` determines which record contains the field. Agda 2.8.0 can
postpone the choice. Extend the [postfix rule](1574_delay_overloaded_postfix_projections.md)
to a checked prefix application with only its principal argument written.
Keep the same restriction to direct relevant fields with no erasure.

The placeholder has the expected type. On retry select by the receiver's
record, check the projected value against the original target, including
any omitted size arguments, and equate the result with the placeholder.
Inferred postfix projections still unify their entire field type.
Applications with other written operands still require a known receiver.

Agda 2.8.0 and the release checker accept the two receiver types and
the hidden size example. Both reject the missing receiver type and
the Boolean target for a natural number. All 150 expression tests passed.
Conat now reaches a size constraint at line 638 and remains uncounted.
See the [postfix controls](../bench/history/2026_12_19_prefix_projections/README.md).
