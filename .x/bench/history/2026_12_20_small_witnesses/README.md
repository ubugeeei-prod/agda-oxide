# Preserve small instance solutions in HIR

The [narrower rule](../../../decisions/2898_small_witnesses.md) restored byte-identical HIR for the three
fixtures reported by CI. The same three comparisons failed on
12a7d0f0a. The depth 14 table still passes at 540 steps. Lint and
477 focused cases passed on the combined working tree.

[Reference controls](controls.tsv) ran logrel_mltt
`Definition/Typed/EqRelInstance.agda` with one job on 12a7d0f0a (A)
and the combined tree including the pending continuation change (B).
All eight checks reported one definition. Mean user time was 0.920
and 0.903 seconds, maximum RSS 172,507,136 and 173,342,720 bytes.
These results do not isolate the timing of the HIR fix.
