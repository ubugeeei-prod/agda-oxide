# Preserve independent captures in universe composition

Checking the first component of `hexagon-main` in the upstream smash
product expands a proof of equality between pointed maps. A stack sample
showed ordinary quotation inside `transport_universe` repeatedly opening
shared proofs under binders. Avoiding one evaluation of the proof during
codomain inference only moved the work to the enclosing pair.

Use the same fresh-variable bound as the record opener. Capture a value
when its live rigid variables are all below that bound. Represent the
fresh point by slot zero. Rebuild applications of global heads in
argument order. For a closure with newest capture x and remaining
environment E, abstract over x in E, then apply the result to the
reconstructed x. The existing body and binder keep their indices. This
requires the abstraction itself to be independent of the point.

The traversal falls back to ordinary quotation beyond depth six, on
entering a node with 64 captures, on spines over 20 operands, and on
unhandled dependent shapes. Each variable bound uses the evaluator's
existing depth and step accounting. Operand capture, rewrite rules and
non-unique call inference retain ordinary quotation. No substitution
or result survives as a cache entry across checks.

[Measurements](../bench/history/2026_12_14_universe_lines/README.md)
include an equal-output control. Whether closing dependent second
projections this way would repay its extra variable scans remains open.
