# Check a let under its expected instance

The right-hand side of a local pair pattern in Graded.Derived.Nat
requires the instance bound by the expected function type. Waiting
until the body to introduce it left the binding without evidence.
It also accepted a second instance lambda in the body of an ordinary
let where Agda expected a value.

Use the existing hidden lambda introduction before checking a let
against an instance function. Keep ordinary implicit introduction
for record patterns as before. The local block still checks every
binding, and the instance stays in the extended context.

Agda 2.8.0 and all four evaluator modes agreed on seven standalone
controls. Both pair and simple bindings can consume the instance.
Absent evidence and a second instance lambda in the body still fail.
The expression suite passed 113 cases. See the [root and paired
checks](../bench/history/2026_12_15_let_instances/README.md).
