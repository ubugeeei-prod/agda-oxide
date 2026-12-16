# Keep image inspection for retained Cubical calls

[Equal spines](1343_grouppath_lossy_profile.md) can already discharge
some solving trials. The [experiment](../bench/history/2026_12_16_retained_arguments/README.md)
tries the same principle inside a read-only inspection. When two retained
calls have the same head, compare every argument in read mode. Success
requires replay before solving. Failure falls through to the images
because a constant function may ignore different arguments. The probe
does not repeat itself in the nested read.

The release build passed 3,022 named cases across core, elaboration
and upstream acceptance and rejection fixtures. Two new cases exercise
duplicated arguments, unresolved variables and constant functions. The
old implementation fails the replay assertion on the duplicated tree.

The first 158 lines of GroupPath used fewer instructions but more peak
memory. Both IterativeSets controls needed more work. Keep the trial
out of production. A bounded comparison that can abandon dissimilar
argument trees early may avoid the penalty. The original GroupPath
still exhausts its budget, so the coverage count stays unchanged.
