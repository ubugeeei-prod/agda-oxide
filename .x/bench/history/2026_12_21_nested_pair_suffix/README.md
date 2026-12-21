# Refine the middle field of a left nested pair

In TypeTopology's MultiplicationProperties the equality pattern
at 133:31 used to be undecided. Refining the middle field alone
left an unsolved argument at 133:49. With the typed argument
restricted to the surviving field, the reference check reaches
a separate unsolved ordinal at 431:41. Agda 2.8.0 accepts the
original module. No partial result contributes to coverage.

All ten reduced examples agreed with Agda with double checking
across all four evaluators. A first trial intercepted nullary
constructor heads and broke an existing regression. Restricting
the new case to an earlier source and an inner constructor with
two fields restored that case. Lint and 1,464 named cases passed.
Graded Type Theory's Inequality still checks 2,078 definitions
in 27.20 s user on the combined build.

[ABBA runs](controls.tsv) compare `b6a8030fb` (gu172n) with
this change (ix173n). The 128 mirrored prefix equations check
132 definitions on both builds. The erroneous final proof
retains the mismatch at 270:11. Both controls take 0.01–0.02 s
user with peak RSS at most 27,082,752 bytes. The 128 suffix
equations now check 132 definitions. An independent comparison
of two final fields (ix171ctrl) still fails on both builds,
although Agda accepts it.
