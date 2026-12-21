# Infer the level of a section at a repeated endpoint

At `0badaef78` plus this change all four modes check 424 definitions
of TrichotomousLeastElement in TypeTopology. Previously the signature
at 557:41 had an unresolved implicit level, also blocking DecreasingList
and MultiplicationProperties. Ordinary Agda 2.8.0 checked the module
in 20.10 s. On the combined release including `65e391b6d`, the
reference run took 18.58 s user and lint and 1,308 named tests passed.

[Thirteen probes](probes.tsv) agree with Agda 2.8.0 with double
checking across all modes, including a wrong universe, a missing proof
and a mismatched endpoint. Both ordinary and lossy inference recover
the inferred level.

[Two ABBA series per input](controls.tsv) compare the pinned release at
`0badaef78` (i150n) and this change alone (ul152n). The 192 transports
with an explicit result level check 200 definitions. A final wrong
universe fails at 409:42 on both builds. User time was 0.02–0.03 s
and maximum RSS changed from 27,000,832 to 26,984,448 bytes. With
the result level omitted, only the new build accepts the 200 definitions.
