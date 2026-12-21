# Refine the carrier of a nested record in an index

In the ethane example in Agda Unimath, matching equality at 98:41
now refines the nested carrier. The generated with-function at 98:5
still needs a separate change.

Agda 2.8.0 with double checking and all four evaluators agreed on
[five positive and seven negative probes](probes.tsv). These include
the reverse equality, a dependency cycle and disabled eta. Lint and
1,302 named tests passed.

In [two ABBA series](controls.tsv) on the pinned foundation module
for automorphisms, both releases checked 20 definitions. A is
`0b4a1c60d`, B adds this change. Mean user time rose from 1.2125 to
1.2475 s under concurrent load. Maximum RSS fell from 158,040,064
to 157,466,624 bytes.
