# 3058. Preserve dependent pair arguments after matching indexed witnesses

A relevant instance obligation stores the original arguments and can
use the typed context when created outside generalization. A bound
index and its proof can survive separately after matching a constructor.
Keep free projections before the witness and the remaining tail after it.
Check the eta pair, owner, exact field paths and the fresh bound proof.
Cap the walk at eight fields and keep the original fallback for other
shapes. Generalization still reconstructs its original bound slots.

Do the modules importing Sigma/Weak now finish? See the
[measurements](../bench/history/2026_12_21_projected_witnesses/README.md).
