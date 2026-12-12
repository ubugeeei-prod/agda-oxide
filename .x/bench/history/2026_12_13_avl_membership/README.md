# AVL membership checks

Compare the development build at c89a04d5 with the
[AVL changes](../../../decisions/0964_avl_membership.md) on Darwin arm64,
OxCaml 5.4.0+ox. Run each checker in a fresh process using
`/usr/bin/time -lp agx check --include <src> <src>/Data/Tree/AVL/Indexed/Relation/Unary/Any/Properties.agda`
from standard library v2.4. Both checked the same 47 definitions
and produced identical output. Discard one warm-up pair and alternate
the order for [seven measured pairs](checks.csv).

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.40 | 0.40 |
| User seconds | 0.38 | 0.38 |
| Peak RSS bytes | 85,295,104 | 85,295,104 |
| Retired instructions | 3,652,638,570 | 3,652,723,417 |

Instructions rose 0.0023%. Time and peak RSS medians were unchanged.
The map and set clients themselves now check more declarations, so
their elapsed times would compare different amounts of work.
