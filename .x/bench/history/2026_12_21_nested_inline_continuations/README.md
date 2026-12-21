# Keep nested inline continuation inputs scoped

On the pinned release compiler each evaluator checks 2,860 definitions
in Graded Type Theory's substitution introduction for `Nat`. With one
job and compact diagnostics, the reference run took 124.23 s user
and 2,812,084,224 bytes peak RSS. All four finished below 2,823 MB.
The earlier full substitution crossed the external 4 GB watchdog.

[Paired controls](controls.tsv) use the projected continuation test
with six nested bindings from `x0` to `x5`. Each of five additions
sums ten copies of the preceding input. The final call is `f n`
for the positive case and `f (suc n)` for the negative case.
In ABBA order the release at `549d14c99` (`fe127n`) and the change
(`gn131n`) both checked six definitions and rejected the nondecreasing
call at 14.1. Positive user time dropped from 0.08 to 0.01 s.
Peak RSS across both controls fell from 37,289,984 to 17,743,872 bytes.

Two valid and five nondecreasing reduced cases agreed with Agda 2.8.0
with double checking in all four modes. Lint and 1,503 named cases
passed, including the termination differential test.
