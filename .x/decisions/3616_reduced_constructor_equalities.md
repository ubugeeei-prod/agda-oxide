# Preserve constructor endpoints during weak head reduction

The [open carrier](3615_open_equality_carriers.md) can survive
inferType and then lose both constructor tags to reduce. Weak head
reduction does not inspect the arguments of an equality. When both
visible arguments are available, reflect the two checked constructor
applications and keep the hidden arguments opaque at their actual
types. Require an explicit definition, the saturated builtin equality,
the original scope and ordinary reduction without rewriting.

Agda 2.8.0 with double checking and all four release evaluators accept
the right tag through reduce. They reject a wrong tag, unequal
payloads and a discarded goal with an unsolved carrier parameter.
The previous release withheld even the two matching constructors.

The pinned Propositional example advances from 193:39 to 213:36.
What can reduction expose about a product with an open parameter?
No file is credited.

One Substitution control crossed a host pause (519.12 seconds wall
time, 1.62 seconds user CPU). Keep the sample and compare CPU only.

See the [control measurements](../bench/history/2026_12_23_reduced_constructor_equalities/README.md).
