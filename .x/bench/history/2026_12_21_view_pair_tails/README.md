# Keep the tail of a pair after splitting a view

In Graded Type Theory, Quotient now passes the indexed split at
418:24 and stops at a second equality at 449:10. The [four modes](probes.tsv)
at `0c4d5034d` plus this change agree with Agda 2.8.0 with double
checking on four positive and six negative small cases. The larger
wrapped negative still fails, now at the call in column 10 instead
of the argument in column 16. Lint and 1,012 named cases passed.

[ABBA controls](controls.tsv) use `0b4a1c60d` as A and the same
context change on that release as B. The positive input has 512
views and checks 3,595 definitions. The explicit negative fails
with the same type mismatch at 2582:10. All eight runs took 0.05 s
user. Retired instructions increased about 2.2% and maximum RSS
rose from 36,536,320 to 37,093,376 bytes.
