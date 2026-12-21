# Recognize a complete rigid application in a forced index

The Graded Type Theory stability proof previously failed termination
at 49:3. The release build on `276f8a36f` with this change checks
1,181 definitions in reference mode with default checker limits
and `OCAMLRUNPARAM=o=35`. It used 70.02 s user with peak RSS
of 3,462,987,776 bytes. On `f3348eb6b` with this change the
related weakening proof checks 2,046 definitions in 70.16 s user
with peak RSS of 3,411,312,640 bytes. Agda 2.8.0 checked the two
pinned roots in 45.47 and 52.73 s elapsed.

The four evaluators agree with Agda 2.8.0 with double checking on
[24 reductions](examples.tsv). Seven check. All seventeen negative
cases still fail termination. Lint and 2,059 native cases passed
including 97 termination cases and the coverage differential.

[ABBA controls](controls.tsv) on `276f8a36f` (`base190`) and this
change (`gs191n`) compare 1,024 mutual pairs. With 2,057 definitions,
mean user time changed from 0.080 to 0.070 s. The first run took
0.60 s elapsed. Peak RSS rose from 36,012,032 to 36,306,944 bytes.
Both builds reject a sibling instead of the dot on the final pair
at 6157:3. Mean user time changed from 0.075 to 0.070 s and peak
RSS rose from 36,012,032 to 36,372,480 bytes.
