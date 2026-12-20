# Keep copied pair indices under new binders

[CI on 0422f15d6](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/50688232873)
caught an unexpected acceptance in the heads suite on both architectures.
The release at 46482acfc accepted a projected function after inserting
two implicit arguments. Agda 2.8.0 rejected the same example with
UnequalHiding. The guarded release again rejects it with unresolved
arguments, preserving the existing negative assertion. The overloaded
constructor still accepts the complete field.

On a combined build with inherited family levels, all 89 heads, 14
context and 16 session cases passed. The two independent reductions
still pass. The wrong endpoint and the missing proof both fail.
Requiring the pair to be the newest slot rejected the valid case too.

The [eight runs](controls.tsv) compare that combined build before
and after the guard on Equality's Function-universe. One reference
worker with compact diagnostics checked 1,495 definitions each time.
Mean user CPU fell from 3.0900 to 3.0475 s and maximum RSS increased
from 277,676,032 to 278,446,080 bytes under concurrent load.
