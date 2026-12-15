# 1587. Separate the positivity checker by responsibility

The owner requires at most 666 physical lines in each handwritten source,
test, proof or example file. Keep the Agda 2.8.0 occurrence semantics and
the checker's resource accounting unchanged.

## Test suites

Keep the public checker examples, generated mutual blocks and the optional
`AGX_POSITIVITY_DUMP` entry point in `positivity_test.ml`. Exercise the
occurrence algebra and parallel edges in `positivity_graph_test.ml`. Group
the remaining examples by datatype, constructor scan and function analysis.
Each suite is a separate Dune test.

All 55 named cases pass, including both pinned differential digests for
1,500 and 1,000 generated blocks. Reassembling the case bodies in their
original order with the original suite headers and four separators
reproduced the 1,907-line source byte for byte.

## Implementation and proofs

`positivity.ml` still closes the mutual group and checks the constructor
telescope. Keep graph labels, closure and diagnostic walks together in
`positivity_graph.ml`. Only term and case-tree traversal and the on-demand
function solver need to be mutually recursive in `positivity_scan.ml`.
Keep the graph types and operations available through `Positivity`.
No state or callback was added to break a dependency.

Keep bounded reachability and the INLINE witness in `positivity.agda`.
Re-export the abstract walk characterisation, six-element semiring and
input label laws from same-directory siblings under decision 1613. These
are specification proofs. The only implementation comparison is executable.

Agda 2.8.0 checked the modules with `--safe --without-K` and ignored
interfaces. Agda Oxide checked all four roots in all four evaluator modes.
The five suites plus datatype, record and proof controls passed 192 named
cases. Comparing 57 probes before and after the split preserved successful
declaration counts and step totals, one-step-short resource failures and
typing diagnostics in every mode. The [benchmark record](../bench/history/2026_12_15_positivity_modules/README.md)
includes the small allocation changes and timings.
