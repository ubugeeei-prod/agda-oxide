# Three graded Boolean modules

The [previous ledger](../2026_12_15_let_instances/README.md) and
[three additional paths](additions.txt) cover 3,504 distinct files in
the 9,424-file manifest. Graded Type Theory now covers 287/472.

With the instance introduction change in `990199b73`, the reference,
cached, projection and native evaluators checked each original root
with one job and the default limits. Their compact reports matched
byte for byte. Agda 2.8.0 accepted each file from an identical source
copy with the pinned libraries and no default libraries.

| Root under Graded/Derived/Bool | Definitions |
| --- | ---: |
| Erased | 1,484 |
| Greatest-lower-bound | 1,445 |
| Nr | 1,443 |

The source revisions are Graded Type Theory `fbe73619` and standard
library `2a5a0dec`. The separate Graded/Derived/Sum check exhausted
the default budget and contributes no path.
