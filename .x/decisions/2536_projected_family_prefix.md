# Prune an eta-expanded projected function with an independent receiver

In STLCSubst.Semantics.Rules the equality in a transport supplies a
lambda applying the environment projection of a neutral call to the
bound variable. Remove only a suffix of consecutive fresh arguments.
Quote the retained receiver and field at the extended scope and check
for occurrences of those binders before lowering the prefix. Retain the
previous bare-variable restriction for named heads.

The pruning test distinguishes a captured receiver and a different final
argument. Both checkers accept the reduced transport and reject changing
its first index to a successor. The pinned file advances from line 143
to a mixfix parse failure on line 311. No coverage credit yet.

See the [control measurements](../bench/history/2026_12_18_projected_family_prefix/README.md).
