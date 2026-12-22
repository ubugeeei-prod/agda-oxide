# Take a pointwise domain from the function applied to it

[2586](2586_pointwise_pairs.md) postpones an unannotated lambda returning a
dependent pair while its domain is open, since an instance in the body may
need the fields of that domain. Cubical f92da774's
`Algebra.AbGroup.Instances.Pi` passes `λ x → AbGroup→Group (G x)`. No
instance is involved there: the declared type of `G` gives the type of `x`.
Waiting left the product group without its index type, and
`Algebra.AbGroup.Instances.FreeAbGroup` ran out of steps at line 566. Nine
recorded modules import it.

Follow the explicit arguments of an application beside the type of its head.
Check the lambda at once when the binder is an argument whose parameter type
is known, including one inside nested parentheses. Keep waiting when

- the parameter type is itself an argument of the head, as in `pair x`,
- the head takes an instance argument first,
- the head is a parameterized member or not a plain name.

Tests observe the choice through the operand at which a conflict is reported,
and check the polymorphic and instance cases with both domains. The pointwise
path rule is unchanged.
