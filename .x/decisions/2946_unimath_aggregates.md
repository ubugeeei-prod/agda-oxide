# 2946. Check the category theory and trees imports alongside quotient exponents

Revisit roots whose dependencies have entered the cumulative ledger.
The category theory and trees modules contain 176 and 66 public imports
respectively. Each root checks its imports in a fresh process and reports
zero local definitions. The quotient exponents module checks 61 definitions.
Each accepted path contributes just one entry, without counting its imports
again. No checker changes were needed for these three additions.

The separate upstream checks took 331.61 s for category theory, 42.00 s
for trees and 5.82 s for quotient exponents. Both upstream and local
checks used matching input bytes. How many importers can now finish
through the quotient exponents module? See the
[measurements](../bench/history/2026_12_21_unimath_aggregates/README.md).
