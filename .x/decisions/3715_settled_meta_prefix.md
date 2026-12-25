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
answer. A forked session copies the prefix together with the metas it
describes. Resuming a check from a checkpoint then charges the same steps as
a check from the start.

The scan charged one step per 64 metas on every question. The new scan
charges the same rate for the metas it visits, so a check spends at most as
many steps as before.

Settlement asks the same question before it reads a solution back. In an
ordinary file, when every meta is solved or kept, no solution can wait for
one. Read a solution only when the store is still open, and ask again only
after a meta was added, solved or retracted. In agda-unimath's
`pisano-periods`, one reading took about 300,000 steps and the declarations
settle dozens of such solutions. See its
[measurements](../bench/history/2026_12_25_pisano_periods/README.md).

The size-change closure kept its calls in an association list keyed by
caller and callee. A ring of n functions relates n² pairs, and every update
walked the list. Use an ordered map, which visits pairs in the same order as
Agda's graph maps, and index the found calls by caller. Compare dense
matrices eight bytes at a time and stop at the first incomparable cell.

The [measurements](../bench/history/2026_12_23_settled_meta_prefix/README.md)
include the paired corpus, the files that looked slower and the scaling runs.
