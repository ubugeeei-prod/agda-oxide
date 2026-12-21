# Infer an eta record before checking motive indices

The release at `a718f2e8b` failed on Tools.Product at
214:50. With the change, all four evaluators checked its
27 definitions at default limits. This restores an existing
entry. The positive and negative reductions agree with Agda
2.8.0 using double checking on ten inputs, including prefix
and infix constructors, wrong indices and unsolved holes.
Lint, 1,374 native cases and 30 module system output
comparisons passed.

The [ABBA controls](controls.tsv) compare `xp250base` at
`a718f2e8b` with `xp250c` including this change. Both ran
the reference evaluator with one job and garbage collection
setting `OCAMLRUNPARAM=o=35`. With explicit carriers, 160
mixed prefix and infix uses checked 486 definitions in 0.01 s
mean user time. Peak RSS rose from 26,017,792 to 26,034,176
bytes. Swapping the last pair failed at 333:22 in both
builds at 0.01 s and 26,050,560 bytes. PerfectMaps checked
399 definitions at 1.43 to 1.42 s mean user time with peak
RSS of 126,746,624 to 126,713,856 bytes.
