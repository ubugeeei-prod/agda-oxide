# Wait for the domain of a map returning a copattern lambda

In a map such as `λ x → λ where .fst → x .field`, the projection of
`x` needs the record parameter. Classify that operand with the
clause lambdas. Consume the dependent index and a written implicit
carrier before allowing the expected result to determine the source
of the map. Reuse the constrained application machinery and charge
for traversed parentheses.

Both ordinary and lossy conversion agreed with Agda 2.8.0 on a valid
map, a phantom parameter left open and a wrong record field across
the four modes. KanExtension checked 175 definitions. A synthetic
[workload](../bench/history/2026_12_13_lattices/README.md) shows a cost
for repeated deferred maps.
