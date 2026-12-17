# Share completed cubical reads under reopened variables

The [inspection experiment](2342_inspection_peaks.md) left an expensive
interval after inspection 406 in Woset Simulation. A sample had shown
quotation and garbage collection. Measuring at the inspection boundary
separated two operations.

* While settling obligations, `solution_has_meta` asks whether a solution
  contains a pending meta. In 32 large reads, the old evaluator made
  1,301,301,572 lookups after starting the tables. One rejected
  insertion remained available to the next sibling. By the first
  33,554,432 visits the primary table had 12,272 hits and that last
  entry had 40.
* Later, the endpoint rule for Glue fell back to abstracting a whole
  line of equivalences. The ordinary line builder used an unshared
  read. A trial that improved the first operation alone reached 13.1 GB
  RSS and was stopped.

## Common evaluator

Use the [rotating face table](0985_face_collisions.md) for cubical
quotation and negative occurrence queries when the path primitive is
present and neither rewriting nor operand capture is active. Retain the
4,096-node start threshold, the primary table and its eight probes.
On the first rejected insertion allocate 64 buckets of eight entries.
The table expires with the traversal. A positive occurrence still ends
the search immediately. Only completed negative results are published.

Use the [reopened-variable test](1424_reopened_variables.md) on both
the primary and overflow paths of the face policy. At the same opening
level, two lambdas with identical binder and application code may
have rebuilt up to eight matching bare nonnegative rigid variables
above a physically shared tail. A different level, an elimination or
a suspended operand prevents the extended match. The check never forces
a cell. Opening the closures supplies the same fresh variable, and the
store is fixed during a read. Keep ordinary identity hits and the
existing same-environment rule. A matching hash alone cannot succeed.

Use this reader for each component of the fallback abstraction in
[Glue transport](1227_glue_opening.md) under unique inference with the
same exclusions. The two endpoints still use their respective arguments.
The shared outer environment contains the earlier levels. Each invocation
owns a fresh quotation, even when closing several components with one
line builder. Preserve the earlier direct branch rule, the ordinary
line builder elsewhere and the special handling of lossy lines.

These checks use facts already available in a single traversal. They
need no execution history, learned specialization or code generation.
Keep them in the evaluator. The private EvalJIT driver measures the
remaining work under its existing specializations. Its trusted boundary
and RuntimeJIT are unchanged.

## Evidence and limits

The [comparison](../bench/history/2026_12_17_cubical_readback/README.md)
records 98.50% fewer visits in the measured predicate interval. Through
the next assignment the ordinary checker used 77.51% fewer instructions
and the private driver used 82.11% fewer. The number of visits can still
exceed the number of distinct graph nodes. Probing and prefix comparison
have constant bounds, and eviction can cause repeated traversal. No
linear worst-case bound follows.

The [quotation model](../../agda-oxide/semantics/core/eval/eval_quotation.agda)
assumes that a hit represents the same completed read. The
[table tests](../../agda-oxide/semantics/core/eval/eval_quotation_test.ml)
exercise the primary and overflow paths, the eight-cell limit, changed
variables and solutions. The [Glue tests](../../agda-oxide/semantics/core/eval/eval_glue_test.ml)
compare with ordinary abstraction in four evaluator modes and check
component isolation and exclusions. These are executable checks. They
do not prove refinement of the implementation.

At a later Glue fallback one equivalence line already exceeded 41
million visits. Closing independent captures directly changed the
inspection sequence and still exhausted 600 million steps. Leave that
trial out. Can the endpoint rule establish independence for more
captures before it constructs either branch?
