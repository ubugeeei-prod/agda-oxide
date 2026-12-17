# Distinguish a changed continuation argument

Two release comparisons used the [four Calf controls](../2026_12_17_guarded_proofs/README.md)
on 8a0e8df62 (night) and the evaluator change (etaArg), with identical
output in every run.

The [first comparison](controls.tsv) took 0.51 and 0.50 s before,
0.77 and 0.50 s after. In the [repeat](repeat.tsv), the baseline took
0.50 and 0.51 s and the change took 0.53 and 0.50 s. Peak RSS across
both groups rose from 89,800,704 to 89,849,856 bytes. The first candidate
run was slower. These controls measure existing successes.
