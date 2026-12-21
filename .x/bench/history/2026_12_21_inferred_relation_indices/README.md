# Retain both indices of inferred local relations

The [release controls](controls.tsv) compare `41c2765d6`
(tt232l) with this change (is67p2). The isolated build uses
the original helper name before formatting and test additions.
LatticeOfCompactOpens checked 418 definitions in both builds.
Mean user time changed from 2.495 to 2.465 s and peak RSS from
196,935,680 to 195,739,648 bytes. Groups.Type checked 96
definitions. Mean user time rose from 0.740 to 0.750 s and
peak RSS from 99,385,344 to 99,581,952 bytes.

Iterative.Sets previously reached an external memory guard.
The candidate checked all 244 definitions with the source
unchanged. An inferred depth-seven local proof now fits 5,000
steps. [Depth twelve](depth.tsv) still exhausts that budget
in all four evaluators. Changed arguments, an independent
later variable and an unknown name were rejected. The isolated
suites passed 296 cases.
A combined candidate with the callback and nonterminating
signature changes passed 2,479 cases. After updating to
`6d716f7ee`, lint, 1,061 targeted cases and 30 module-system
HIR cases passed.
