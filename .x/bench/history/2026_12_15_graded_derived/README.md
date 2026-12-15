# Graded Type Theory and two concurrent replays

Union the following lists using `LC_ALL=C sort -u`. All 3,439 entries
occur in the pinned manifest. This is a cumulative lower bound across
9,424 paths in 47 projects.

- [Previous 3,431 paths](../2026_12_15_scope_graded/README.md)
- [Four Graded Type Theory roots](additions.txt)
- [Three stdlib-classes roots](../2026_12_15_record_field_parameter_constraints/additions.txt)
- [One TypeTopology root](../2026_12_15_type_topology_substitution/additions.txt)

The [record checks](../2026_12_15_record_field_parameter_constraints/README.md)
bring stdlib-classes to 77 of 98.
[Lambda substitution](../../../decisions/1930_type_topology_substitution.md)
adds 121 checked definitions.

Graded Type Theory reaches **267 of 472**. These paths were absent from
the ledger. No particular implementation change is credited for them.

| Module | Definitions |
| --- | ---: |
| Graded.Derived.Lift | 689 |
| Graded.Derived.Vec | 1,690 |
| Graded.Heap.Usage.Inversion | 1,440 |
| Graded.Substitution.Decidable | 1,151 |

Use Graded Type Theory fbe73619 and standard library 2a5a0dec.
Run the development build of 59f0b3c14 with the
[getType change](../../../decisions/1904_signature_queries.md). For each
original root run `ag2o check --jobs 1 --diagnostics compact --eval-mode
MODE --include GTT --include STDLIB/src FILE` in its own process.
Reference, cached, native and projection accepted each root with the same
definition counts and default budgets. Agda 2.8.0 accepted each root
using the two exported libraries and library descriptors from the
[previous replay](../2026_12_15_scope_graded/README.md).
