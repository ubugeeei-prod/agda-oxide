# Preserve a dependent tail after an equality copies a parameter

The second equality at 449:10 of Graded Type Theory's Quotient
now passes. The next failure on the isolated change is at 1691:17
when checking a local definition. The [combined release](probes.tsv)
on `d69544a6f` plus this change agrees with Agda 2.8.0 on four
valid and three invalid sequential equality matches in every mode.
Lint and 1,278 named tests passed, including wrong owner, projection,
depth and hidden parameter cases.

[ABBA comparisons](controls.tsv) on `ab9ab49ad` and this change
alone consistently check 3,589 definitions and reject the negative
case at 3087:3. User times are 0.07–0.08 s. Maximum RSS for the
positive case fell from 38,748,160 to 38,584,320 bytes. One cold
launch took 1.10 s elapsed. A [warm repeat](warm.tsv) gave the same
results in 0.09–0.10 s elapsed, with a small increase in instructions.
