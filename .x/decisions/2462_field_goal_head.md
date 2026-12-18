# Reflecting a constructor field goal

In Numeric.Nat.Properties a tactic fills the equality argument of
`diff`. It first needs the name at the head of that equality.
The clause target describes the result of the whole constructor.

Keep the partial application only while checking the macro operand.
Match its token and the registered hole's environment and expected type
by identity. Locate the field after the omitted constructor parameters
and the fields already supplied. Use the checked signature to expose
a fixed datatype head only when it agrees with the inferred type.
As with [clause goals](2450_refined_goal_head.md), withhold its spine.

Agda 2.8.0 with double checking and Ag2O accept a direct equality
probe and reject a wrong name and a false equation. Agda can also
inspect the argument list. Ag2O still rejects that last case.
The original module now reaches the nested tactic at line 26.

See the [control measurements](../bench/history/2026_12_18_field_goal_head/README.md).
