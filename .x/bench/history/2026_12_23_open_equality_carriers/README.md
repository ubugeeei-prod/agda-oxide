# Reflect constructor endpoints with an open equality carrier

Release A (d31f547fc) and B (the [change](../../../decisions/3615_open_equality_carriers.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6275 and 1.6125 seconds
of user CPU. Maximum resident sizes were 204685312 and 204636160
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0400
and 3.0725 seconds with peak resident sizes of 286916608 and 286556160 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4850 and 1.4950 seconds
with peak resident sizes of 205078528 and 204783616 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6200 and 2.8425 seconds
with peak resident sizes of 287604736 and 288260096 bytes.

User CPU changed by -0.9% and 0.7% for Substitution, and by
1.1% and 8.5% for Function-universe. These controls include
other activity on the host and establish no general speedup.

The 8.5% increase prompted a [repeat with both starting orders](function_universe_repeat.tsv).
The builds are still A (`d31f547fc`) and B (`14ed0de9c`). All 16
outputs matched. The first eight ran A B B A B A A B and averaged
2.7425 and 2.8900 seconds of user CPU (+5.4%). Swapping the order
to B A A B A B B A gave 3.0875 and 3.0325 seconds (-1.8%). Mean
retired instructions differed by less than 0.1% in each repeat.
Wall time varied from 2.44 to 14.30 seconds under concurrent load.
These measurements do not resolve a consistent time difference.
