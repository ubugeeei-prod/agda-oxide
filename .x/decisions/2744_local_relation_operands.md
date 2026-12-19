# 2744. Check actions after their local relation is known

A morphism f in a naturality law can have type x ⇒ y where the
instance for ⇒ still waits for the types of x and y. In a nested
binary operator with f on the right, let the other operands constrain
those types. Delay only a direct local with a projection on an
outstanding instance. Replay the original tree through the ordinary
checker, which still has to resolve the instance.

The local action example checks in Agda 2.8.0 and Ag2O. Both reject
a Boolean action where a natural number is needed. Cat.NT now passes
line 130 and reaches the untyped binder on line 157. See the
[control](../bench/history/2026_12_19_local_relation_operands/README.md).
