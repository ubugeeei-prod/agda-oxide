# Avoid evaluating projections unused by a solved family

The release build with named module arguments (tt21app) exhausted
the default budget in deprecated/alpha-beta after 27.55 s user and
143,622,144 bytes peak RSS. With this change on top (tt21) the module
checks 511 definitions in 1.85 s user and 123,977,728 bytes peak RSS.
Both builds use `ed75c93a2` as the base. The [small test](steps.tsv)
also moves from a resource failure to eight definitions at 100,000
steps. Demanding the projection still exhausts this budget. The tests
retain the invalid proof and dependent family cases in all four modes.

For an [equal-output comparison](controls.tsv), check the 104
definitions of Games.FiniteHistoryDependent in reference mode with
one job and `OCAMLRUNPARAM=o=24`. In ABBA order, mean elapsed time
rose from 1.305 to 1.330 s, mean user time stayed at 1.220 s and
peak RSS fell from 93,847,552 to 93,356,032 bytes. The combined build
with the other elaboration changes passed lint and 2,421 named cases.
