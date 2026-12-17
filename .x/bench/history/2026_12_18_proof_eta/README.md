# Prune before proof eta

Repeat the [guarded application controls](../2026_12_17_guarded_proofs/README.md)
using the same arguments and pinned release compiler. All four outputs
were identical. [Darwin time -l](controls.tsv) recorded 0.55 and 0.62
seconds for 6e8c0c7f1 (args), 1.26 and 0.61 for this change (prune).
The first candidate took longer. Mean user time rose from 0.505 to
0.515 seconds. Peak RSS across each pair rose from 89,292,800 to
89,915,392 bytes. Package checks were running concurrently.
