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
