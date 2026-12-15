# Check postponed pattern lambdas before reporting instances

In stdlib-classes, the branches of `case _ ≟ _ of λ where …`
constrain the carrier of the earlier comparison. The pattern lambda
waits because its record argument still has open parameters. At the end of
the declaration the enclosing result type has given its branches enough
information to check and infer those parameters. Reporting the unresolved
instance first prevents that check.

Retry equations, constructors and instance search as before. Finish
postponed lambdas before the final instance search so their bodies can
constrain its goals. During signature generalization, preserve the early
final search because ordinary search defers goals involving generalizable
variables. The checker still reports any unresolved instances after
checking the bodies.

Agda 2.8.0 with `--double-check` agrees on the reduced dependent record,
its ordinary constructor spelling and its no-eta variant. Explicitly
requesting the Boolean instance where the branches require natural numbers
fails. Discarding the instance's parameter in the branches leaves the
choice unresolved. See the
[package and timing results](../bench/history/2026_12_15_final_pattern_lambdas/README.md).
