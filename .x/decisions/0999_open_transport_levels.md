# Transport functions at separate open levels

`Cubical.Structures.Parameterized` needs both the path in a contractible
fibre and transport of a function between two universes. The join of the
two levels cannot supply the individual lines for the backward filler
and forward result. Extend [closed levels](0729_closed_function_transport_levels.md)
when both checked Set levels are rigid variables outside the Pi. Account
for pending arrow binders when computing their indices. Evaluate the
terms in the codomain closure and abstract over the fresh interval point.
Mixed levels and arbitrary source joins still use the existing fallback.

Scope the evidence like a domain tactic during substitution, quotation,
free-variable analysis and closure capture. During meta solution only,
discard the pair if either level cannot be represented in the solution.
Making it mandatory blocked a valid solution in `Foundations.HLevels`.
Keep tactics, domains, bodies, depth limits and resource failures strict.
`rename.TransportLevels.recover` shows that a surviving pair of variable
positions restores both variables in order. Agda 2.8.0 with double
checking and agx in safe mode checked this specification. It does not
prove the evaluator or general substitution of level expressions.

For a congruence, infer the independent path argument before checking
a lambda with unknown input when the path carrier at a fresh point
is convertible to that input. This lets a projected path receive an
interval argument. Preserve the existing type-family case, dependency
guard and application order.

Agda 2.8.0 and all four agx evaluators agreed on dependent transport,
an ordinary arrow and a projected path. Both missing transports and a
wrong endpoint failed. All nine affected native suites passed. Three
separately compiled mutations failed the new tests: swapping the lines,
retaining out-of-scope evidence and requiring both scheduling conditions.
The unmodified suites passed again. Parameterized checks five definitions.
[Paired controls](../bench/history/2026_12_13_open_transport_levels/README.md)
include the RSS increases. Can mixed levels use the same representation
without increasing the cost for closed levels?
