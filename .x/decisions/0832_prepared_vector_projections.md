# Bind checked vector projections to validated input descriptors

A successor-indexed input determines its hidden predecessor, its full length
and its first element. The pinned standard library returns the hidden index
for length and reads one constructor field for head. A previous experiment
addressed a user-defined recursive length after a map. For this increment
we used the actual library definitions and the existing Boolean/vector ABI.
[Earlier decision](0820_field_projection_and_vector_length.md)

Validate every input natural once, including elements in an unused tail.
Retain the head and count. The CLI can establish both in a single scan of
decimal text with overflow checked before each multiplication. An empty input,
an invalid tail or an out-of-range element is refused at the input boundary.
The resulting descriptor is sufficient for this projection fragment.

Compile both Boolean leaves against the checked constructor telescopes and
case trees. A projected result is a literal, head, predecessor or length.
Follow calls only when their checked bodies are available and their operands
belong to this fragment. Resolve inferred arguments only through solved
closures with an empty captured environment and supported operands. Budget
each application-spine step, closure instantiation and case-tree visit
across both arms. The compiler declines unsupported terms and reports
resource exhaustion on a spent budget. It publishes a handle only after
admission succeeds. This follows the representation and specialization
conditions in sections 13 and 14 of *Demand-driven checking and JIT language
specification v0.1*.

A session slot holds one immutable projection pair for one declaration in
one checked revision. Rebinding evaluates that pair on a new descriptor.
If both results match, the slot can return the same handle. Otherwise publish
a new handle with its own two tagged results. Older handles keep their values.
The scalar native selector remains available to ordinary scalar entries.

At 1,024 elements, a retained standard-library projection took 5.86 ns on
the descriptor and 91.6 ns through the boxed kernel. Both took about 26.7 ms
when a fresh source check loaded the imports. For an existing CLI head
workload with 32,768 elements, the median paired reduction was 13.08%.
Small inputs and the scalar controls showed small regressions. The results
support reusing projections and eliminating temporary input storage on
this path. Whether projections from other indexed families occur frequently
enough to justify more compiler rules remains open.
[Measurements, controls and replay](../bench/history/2026_12_12_vector_projections/README.md)
