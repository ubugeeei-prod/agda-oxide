# Resolve the argument of a projected carrier

In `pi (pi Nat (λ n → F n → Set w)) (λ P → P zero z)`, the outer
carrier is needed to apply P. The inner quantifier can already
determine that carrier. Its evidence is later than the blocked
projection and cannot be found by looking only at earlier locals.

After the usual searches wait, inspect the single argument immediately
following the projection. Try a later projected instance there once,
retry equations after progress and require the original evidence.
Do not recurse through arbitrary arguments or assume the result is a
function. Agda 2.8.0 and the new check accept z of type F zero and
reject zero of type Nat at that same position.

[Release measurements](../bench/history/2026_12_19_nested_quantifier_domains/README.md)
cover Data.Fin.Interface and Data.Fin.Base. Data.Vec.Interface still
has an unresolved implicit argument on the successor branch.
