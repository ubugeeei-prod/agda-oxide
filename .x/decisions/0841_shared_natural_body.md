# Lower one closed natural body for both Boolean indices

An admitted `Bool → Nat` function with a single case-tree body
has the same result at either index. The natural expression traversal
accepts literals, constructors, earlier closed definitions and checked
arithmetic. It has no operation that reads a local variable. A successful
first traversal therefore supplies the exact value of the second.

Use the checked unsplit tree and the direct result type as the sharing
condition. Fully lower the body with the original budget. This preserves
overflow and unsupported-term diagnostics in the first traversal. If it
succeeds, compare its spent visits with the remaining budget before returning
the same lowered value twice. An entry requiring 128 visits fits exactly,
while one requiring 129 still returns the resource limit. Distinct source
branches retain their individual admissions. This follows the observational
condition in §14.5 and the fixed work accounting in §22.4 of
*Demand-driven checking and JIT language specification v0.1*.

Known-index specialization of a body following 96 definitions fell from
1.254 µs to 0.657 µs. A literal also benefited, while complete CLI timings
varied by input. Extending natural lowering to depend on runtime operands
would require explicit evidence that the body ignores the binder before
reusing its result.
[Measurements](../bench/history/2026_12_12_shared_natural_body/README.md)
