# Stop checking emptiness at the first possible constructor

On the pinned release at `119b66155` (gicbase) and this change
(gic1), NeTypeEq in Graded Type Theory checks the same 1,436
definitions. With one job and default limits the reference evaluator
uses 126.88 and 25.04 s user respectively. Peak RSS drops from
2,874,408,960 to 2,449,997,824 bytes. The separate Inequality
module still rejects the opaque signature at 893:3 in 28.14 s user.

[ABBA controls](controls.tsv) cover an indexed family with 67
definitions and a second input with an uncovered case. The latter
retains its diagnostic at 102:1. Both inputs drop from around 328
million to 158 million retired instructions. In [budget checks](budgets.tsv)
the 30-definition example passes at 900 steps on all four evaluators
after this change. At 100 steps every evaluator reports exhaustion.
Agda 2.8.0 with double checking agrees on the positive and negative
coverage cases.

A separate build on `5a8843f77` with the same production sources
passed lint and 1,671 named tests.
NeTypeEq again checks 1,436 definitions in 26.24 s user with
2,451,357,696 bytes peak RSS.
