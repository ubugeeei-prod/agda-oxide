# Cubical ring instances and abelian constructions

The [five additions](additions.txt) extend the [previous 845](../2026_12_16_direct_sums/checked.txt)
to [850 of 1,257](checked.txt) (67.62%). This lower bound combines
verified runs across builds. The [source digests](sources.sha256)
use Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f. Agda 2.8.0
accepted each unmodified file with `--no-default-libraries`.

The [20 runs](integration.tsv) use the release checker from
[the macro head comparison](../2026_12_16_macro_heads/README.md)
(`pathauto`, the implementation in 0f8e0f5c8). Each mode checked
each root from scratch with the [default limits](../2026_12_16_stuck_spines/README.md).
All four modes agreed on each declaration count. CommRing.Univalence
remains outside this list.
