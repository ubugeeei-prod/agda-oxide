# Refine pair fields against the result of a function

TypeTopology's UF.Powerset-Fin used to fail at 294:16 when
checking the pair (x , a) against e k. All modes of the pinned
release at `47bc2a4e7` plus this change now check 228 definitions.

Lint and 1,168 named tests passed. The [four evaluators](probes.tsv)
agree with Agda 2.8.0 on both orientations of the equality and
reject a field type mismatch, a cycle, a record without eta and
duplicate field variables.

[ABBA controls](controls.tsv) compare the release at `d69544a6f`
(i213base) with the same projection change alone (i213p2). Each
checks 93 definitions of Factorial.Law and 603 of UF.Choice.
Mean user time changed from 3.945 to 3.990 s and 4.255 to 4.100 s
respectively. Mean peak RSS changed from 269.34 to 269.18 MB and
299.69 to 298.72 MB.
