# Refine matching projections of two nested pairs

After this change, the reference checker agrees with Agda 2.8.0
double checking on [14 of 17 examples](examples.tsv), recovering
seven cases and retaining all seven rejections. The three remaining
cases involve projecting a call. The new tests include a reordered
tail, an unavailable source, a cycle and repetition without K.
Lint, 15 context cases and 107 index cases passed on the isolated
change. Integration after `097b32a33` passed 2,433 named cases
including the follow-up checks for neutral calls and eta pairs.

In the [warm reference ABBA run](controls.tsv), A is the release
at `f0e1d6b70` and B includes this change. The 220 repeated
matches check 889 definitions. Mean user time was 0.030 s in
both builds. Peak RSS rose from 29,130,752 to 29,179,904 bytes.
For a wrong final equality, mean user time fell from 0.030 to
0.025 s. The [first run](cold.tsv) includes the cold launch.
