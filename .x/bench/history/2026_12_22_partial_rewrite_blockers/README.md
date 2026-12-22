# Resume partially applied functions after a blocked rewrite

Release A (5dd345dc8) and B (the [change](../../../decisions/3599_partial_rewrite_blockers.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7575 and 1.7400 seconds
of user CPU. Maximum resident sizes were 204914688 and 205242368
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9950
and 2.9650 seconds with peak resident sizes of 275808256 and 276234240 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.7250 and 1.7350 seconds
with peak resident sizes of 204980224 and 205225984 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.1450 and 3.0825 seconds
with peak resident sizes of 276217856 and 276037632 bytes.

Mean user CPU was about 1% lower on both controls in the first
series. It rose 0.58% on Substitution and fell 1.99% on
Function-universe in the repeat. Other builds continued on this
machine and elapsed times varied widely.

The [rewrite control](cast.tsv) used the same manifest roots and
options as Substitution on `src/rewriting/examples/CastDeterministic.agda`.
All eight processes checked twelve definitions with identical output.
Mean user CPU fell from 1.7500 to 1.6875 seconds. Peak RSS fell
from 219,906,048 to 219,332,608 bytes. Mean instructions moved by
less than 0.2% on every control. These runs do not establish a
general speedup.
