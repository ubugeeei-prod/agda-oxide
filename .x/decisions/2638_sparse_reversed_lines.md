# Infer a constant line over a sparse telescope

In Cubical Mini's `Functions/Equiv/HalfAdjoint.agda`, the implicit
family of `ap` at line 61 has only a subsequence of the surrounding
variables in scope. The [interval involution](2173_reversed_interval_families.md)
still determines a constant family when its result can be renamed
through this smaller telescope.

Walk bare variables in strictly decreasing level order on the reversed
spine. Map each level to its position in the meta's telescope. Keep
the fresh interval and every skipped variable out of the inverse.
An out-of-scope occurrence in the result still prevents installation.
The unit test checks both endpoints and a fresh point, an omitted
variable, a repeated variable and dependence on the interval.

The release unification and elaboration tests passed. All four modes
check 22 definitions in HalfAdjoint, also accepted by Agda 2.8.0.
The substitution control used 0.0075 more CPU seconds on average.
The [Fibration runs](../bench/history/2026_12_19_sparse_reversed_lines/fibration.tsv)
had equal mean user time with a small increase in retired instructions.
A genuinely dependent line still needs a different inversion rule.

See the [control measurements](../bench/history/2026_12_19_sparse_reversed_lines/README.md).
