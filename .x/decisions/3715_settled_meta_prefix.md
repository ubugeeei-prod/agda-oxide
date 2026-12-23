# Extend the settled prefix instead of rescanning every meta

`Metas_dependencies.closed` asks whether every meta older than the current
group is solved and unfrozen, or frozen and unsolved. It walked the whole
store for each question. A profile of 625 files sampled from the pinned
corpora spent 7.0% of its CPU samples in that walk, and the share grows with
the number of imported modules.

Keep the length of the prefix already known to be settled, with the frozen
and unsolved metas inside it. A question extends the prefix and asks the
caller's `pending` predicate about the listed metas alone. `set_solution`,
`freeze_meta` and `retract` are the only writers of the two fields. Each
lowers the boundary to the meta it changes first. The listed metas are read
again on each question, so a direct write in a test cannot leave a stale
answer. Forked sessions start with an empty prefix.

The scan charged one step per 64 metas on every question. The new scan
charges the same rate for the metas it visits, so a check spends at most as
many steps as before.

The size-change closure kept its calls in an association list keyed by
caller and callee. A ring of n functions relates n² pairs, and every update
walked the list. Use an ordered map, which visits pairs in the same order as
Agda's graph maps, and index the found calls by caller. Compare dense
matrices eight bytes at a time and stop at the first incomparable cell.

The [measurements](../bench/history/2026_12_23_settled_meta_prefix/README.md)
include the paired corpus, the files that looked slower and the scaling runs.
