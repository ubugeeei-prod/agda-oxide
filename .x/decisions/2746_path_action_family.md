# 2746. Let a path determine the domain of an action

A later path in a dependent action supplies the family A in
`λ i e → e # x`. Delay the two explicit untyped binders when the
first domain is the interval and the second is an unknown family
applied to the new interval variable. The original lambda still has
to check against the inferred telescope.

The two action instances in the probe disagree on whether the
result can be applied. Agda 2.8.0 and Ag2O accept the natural
operand once the path fixes the subject, and reject true at Nat.
Cat.NT now reaches the projected carrier on line 177. See the
[control](../bench/history/2026_12_19_path_action_family/README.md).
