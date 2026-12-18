# Reject escaping path endpoints in a woken equation

An identity from x to y in Cubical Mini takes a fresh z and sends
paths from z to x to paths from z to y. Ordinary function composition
requires a constant codomain. Its result metavariable cannot capture
z, even if a separate argument of that metavariable is still unknown.
Leaving this equation pending let ordinary composition compete with
the identity composition instance.

After a retry still waits, inspect explicit relevant binders over a
variable type. Require a direct endpoint of the builtin PathP to be
the binder itself and a flexible result on the other side whose
closure body omits the binder. Leave dependent closures, singleton
candidates, rewrites and operand capture to ordinary conversion.
The check rejects a trial and never assigns the flexible result.

Agda 2.8.0 accepts the reduced left identity with both instances and
reports MetaCannotDependOn with ordinary composition alone. The old
checker left the first example unsolved. The tests cover both orders,
both endpoints and a dependent result. [Package checks and controls](../bench/history/2026_12_19_escaping_path_domains/README.md)
cover Data.Id.Properties and its re-export. Instance selection in
Data.Nat.Path remains open.
