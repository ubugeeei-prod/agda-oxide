# Infer a pair from two postponed field observations

At 3daf6382, Displayed.Function line 132 in Cubical f92da774 left
`fst (?m Γ) = x` and `snd (?m Γ) = y` after narrowing. The original
type obligation no longer expands this replacement head. When ordinary
solving stops, use both equations to form a candidate pair. Require
the same head, context depth and ordered bare variable arguments.
Charge each sibling comparison and argument to the step budget.
The existing assignment checks scope, and the equations are retried.
Frozen, kept and guarded goals remain protected.

Displayed.Auto line 173 then compares `?F g (fst r) (snd r) = g r`.
Extend [reconstruction under a constructor](0912_wrapped_eta_pair.md)
to a rigid unary function. Require both fields of the same defined
eta pair with relevant fields in each rule. The ordinary inverse
must be able to abstract the rigid function too.

Native cases check both equation directions, a different head, spine,
context or field, a variable out of scope, a frozen or guarded goal,
an irrelevant field and disabled eta. Agda 2.8.0 and four agx modes
accept the safe applied family and reject a duplicated field, disabled
eta and swapping the expected components. All check the original
Displayed.Function. Displayed.Auto reaches a macro that declares a
fresh auxiliary at line 360. See the [shared control](../bench/history/2026_12_13_inferred_pairs/README.md).
