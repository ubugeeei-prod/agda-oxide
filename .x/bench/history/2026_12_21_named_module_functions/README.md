# Retain named functions when specializing a module

The module application in the reduced test passes a function that
could construct a large tree. The selected member does not need the
tree. In the [small control](steps.tsv), the release build on
`ed75c93a2` (base200) exhausts 6,500 steps. The candidate (tt21app)
checks 12 definitions at that limit. A smaller budget still fails.
The native test checks an invalid argument and an unresolved function
in all four modes. Lint and 58 module cases passed.

The [equal-output run](controls.tsv) compares the builds in ABBA
order with one job in reference mode and `OCAMLRUNPARAM=o=24`.
Games.FiniteHistoryDependent checks 104 definitions throughout. Mean
elapsed time rose from 1.245 to 1.665 s. Mean user time fell from
1.145 to 1.110 s and peak RSS from 94,420,992 to 93,716,480 bytes.
With the default checker budget, deprecated/alpha-beta still exhausts
resources in both builds. No new path is counted here.
