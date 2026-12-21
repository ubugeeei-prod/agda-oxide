# Restrict arguments under completed sealed families

In Graded Type Theory, Definition/LogicalRelation/Substitution/Introductions/Identity.agda
stopped at line 1003 column 9 with an unsolved implicit argument.
The release with this change checks 3,575 definitions in reference mode
(135.34 user seconds, 2,855,272,448 bytes peak RSS) and cached mode
(134.79 user seconds). These runs use one job, compact diagnostics and
the normal limits. The failing reference run used 129.06 user seconds
and 2,849,652,736 bytes. Keep the separate inventory unchanged pending
the other evaluators.

For an equal-output comparison repeat the local lambda in the new
expression test 128 times with an explicit argument `make {true}`.
The [ABBA samples](controls.tsv) compare the previous release (a) and
the candidate (b). Both check 259 definitions. Both reject a final
contradictory equality at the same location. Peak RSS changes from
20,905,984 to 20,774,912 bytes on success and from 21,102,592 to
20,971,520 bytes on failure. The first wall time was 1.22 s against
0.02 to 0.03 s for subsequent successful runs. User times are at most
0.01 s, too short to infer a speed change.

Agda 2.8.0 with double checking agrees on the smaller inferred example
and the wrong final index. Lint and 1,406 native cases passed, including
rollback, frozen arguments and a blocker belonging to another head.
