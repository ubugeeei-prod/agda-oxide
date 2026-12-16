# Include high declaration bits in the reduction cache index

A global call index used only the low twelve bits of its declaration
number. Calls 4,096 declarations apart competed for the same three
slots. An import lineage can move a group of calls into a different
part of the global table and change which reductions are repeated.
On Cubical f92da774 the direct Ring.Properties check passed but the
same dependency under Ring.BigOps exhausted its budget at 320:37.

Fold four six-bit groups into the existing six-bit index. The default
four million globals fit in 22 bits. Keep the full callee comparison,
argument comparisons, depth checks, replacement order and disjoint
solution entries. Each lookup still probes at most three global slots
and the combined table remains 256 slots. The new test stores 64 calls
at each of two strides. The old implementation loses the first call
even at the smaller stride. The existing collision tests still evict
entries and reject incomplete matches.

A larger table passed BigOps but violated the capacity test. Promoting
hits within a set exhausted the same budget earlier, at line 302.
Skipping a redundant comparison of shared spines alone was insufficient.
The [measurements](../bench/history/2026_12_16_global_call_buckets/README.md)
include slower timings. This change cannot guarantee that a different
import order preserves cache hits or the exact work remaining.
CommAlgebra.Properties still exhausted its budget in Ring.Properties.
