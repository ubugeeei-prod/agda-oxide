# Infer endpoints from the remaining field of a pair

Matching two index equalities can leave a captured pair in the form
`(x.fst , (x.snd.fst , y.snd.snd))`. Passing it alongside `x` repeats
the indices in a fresh metavariable's arguments. The inverse cannot
recover independent variables for this spine.

Pass the tail alone for this slot when both canonical indices come from
the same earlier bound variable. Keep the existing relevant eta pair,
rewriting and operand capture guards. Already allocated metas keep their
argument lists.

Agda 2.8 with double checking accepts the new congruence case. The old
release left the argument of `cong` unsolved. The change passes the case,
89 index cases in total, 367 unification cases and the focused suites.
The pinned interval implementation checked 620 definitions in each of
four modes on this base. Recheck the integrated revision for the ledger.

See the [control measurements](../bench/history/2026_12_20_pair_tail_arguments/README.md).
