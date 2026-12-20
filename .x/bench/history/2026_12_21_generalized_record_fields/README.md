# Recover eta record dependencies before generalization

In Equality, Container.Indexed.Algebra now reaches line 555 from
69 and Container.Indexed.Coalgebra reaches 415 from 68. Both still
need implicit arguments in the lift-positions equivalence. Neither
is counted. Ordinary Agda 2.8.0 accepted both. Its additional double
check fails in the imported Equality module as recorded for Group.

The reduced record family and the variant under an extra binder
now check as in Agda with double checking. The checks reject a
missing field equation, a non-eta record, an application at zero
instead of a fresh index, and false reflexivity. Lint and 1,540 named cases
passed. On the combined build Group and Integer still checked
2,474 and 897 definitions.

The [control runs](controls.tsv) use Equality's Function-universe,
reference evaluation, one job, compact diagnostics and default limits.
The two OxCaml 5.4.0+ox release builds checked 1,495 definitions each.
A is a829ab720 and B includes this change. Mean user CPU rose from
3.030 to 3.075 s. Maximum RSS fell from 277,954,560 to 277,512,192
bytes.

In an [earlier combined comparison](combined_controls.tsv), A is 0426f3048 with the instance and trailing witness changes. B also
includes leading witness handling and this generalization change.
Mean user CPU rose from 3.0825 to 3.0900 s and peak RSS rose from
277,495,808 to 277,856,256 bytes. Other checks ran concurrently.
