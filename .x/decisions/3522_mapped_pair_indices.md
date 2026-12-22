# Retain bundle applications in mapped pair indices

A list index can compute to a constructor whose head is the image
of a point under a bundled map. Reading just the reduced pair loses
the map and its evidence before the constructor equality is used.

Refresh two-field constructor calls through their checked arguments
in ordinary lossy evaluation. For a pair produced by applying an
operation to a bundle and a variable, run the usual index checks on
the reduct first. A retained call must also be free of metavariables,
mention only earlier relevant runtime variables and pass the dependency
check through their types. Keep the shared context refresh unchanged.

Agda 2.8.0 with `--double-check` accepted the mapped-pair example,
and rejected reversed endpoints, missing evidence and the variant
without lossy inference. A trial retaining every call also solved
an ambiguous higher-order law that Agda left open, so the rule is
limited to pairs. The TypeTopology Grayson module passes all four
evaluation modes. Taboos still exhausts the checking budget.

See the [control measurements](../bench/history/2026_12_22_mapped_pair_indices/README.md).
