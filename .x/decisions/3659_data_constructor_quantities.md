# Respect indexed constructor quantities without K

The same erased partial application as for records also occurs for
plain datatypes. In [Agda's data rule](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Rules/Data.hs#L121-L128)
the presence of indices matters. Under `--erasure`, erase the data
parameters for unindexed constructors or with K enabled. Preserve
their declared quantities on indexed constructors without K. Close
both signatures in the same context so the written and checked types
agree. Keep module parameters and field quantities unchanged.

All four modes agreed with Agda 2.8.0 with double checking on five
examples, including explicitly passing an erased type to an indexed
constructor with and without K, and misusing an erased field value.
The datatype suite passed 102 cases. The combined check passed 8,797
native tests and 477 safe specifications. Both Equality tactic controls
passed. Function-universe user CPU rose in both rounds (6.3% and 8.8%)
with less than 0.1% change in mean instructions. Recheck this spread
on a quieter host. No coverage entry changes here.

See the [control measurements](../bench/history/2026_12_23_data_constructor_quantities/README.md).
