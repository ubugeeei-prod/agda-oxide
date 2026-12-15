# Six more roots from mixfix parsing and instance search

The [previous count](../2026_12_15_copied_fields/README.md) and the
three linked lists below have a sorted union of 3,500 unique paths.
All are in the same 9,424-module manifest.

- TypeTopology reaches 441/1,035. The [binding-tail fix](../2026_12_15_type_topology_fixed_binding_tails/additions.txt)
  checks two roots. [Three importers](../2026_12_15_type_topology_binding_tail_imports/additions.txt)
  also pass with the same checker. See their
  [four-mode replay](../2026_12_15_type_topology_binding_tail_imports/replay.tsv).
- stdlib-classes reaches 95/98. The [constructor operand checks](../2026_12_15_constructor_operand_trials/additions.txt)
  enable Test.Decidable (30 definitions). The umbrella still stops at
  Test.Measurable on 711422e1c.

All six unchanged roots passed pinned Agda 2.8.0 and agreed in the
reference, cached, projection and native evaluators.
