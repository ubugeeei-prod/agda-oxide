# Compare suspended natural prefixes with rigid tails

Extend [decision 0951](0951_open_natural_addition.md) with the
[OpenAddition.Rigid model](../../agda-oxide/semantics/core/eval/eval.agda).
Assume addition splits on the first argument and each open tail stays
rigid in the current context. The caller supplies the comparison for
the entire tail, including its eliminations.

Conversion of two open successor chains requires equal counts.
After cancelling those counts, conversion is equivalent to comparison
of the tails. A numeral ends in zero and cannot match a rigid tail.
One observation of a suspended sum preserves its expansion. Peeling
`k` successors from a prefix of length `k + n` leaves exactly `n`
successors, and one observation beyond the prefix blocks.

Substituting a concrete tail into the expansion yields the numeral
computed by adding the prefix to that tail. Assignments respecting
tail comparison preserve successful conversions. Failure has a
different scope. The open chains `n + x` and `suc n + y` fail to
convert for every prefix length, yet agree under `x = 1` and `y = 0`.

Agda 2.8.0 with safe mode and double checking and all four safe agx
evaluators checked the specification. Recognition of the addition tree,
literal representation, resource limits and typed tail comparison
remain outside this proof.
