# Inferring quantified proof domains

Compare release builds from efb7690a1 and the proof-domain change with
the pinned OxCaml compiler. Each process checked [the nine previously
accepted Calf modules](inputs.txt) together in file order with
`ag2o check --jobs 1 --eval-mode reference --diagnostics compact` and
the Calf and standard library src include roots. All four outputs agreed.

The [paired observations](controls.tsv) use Darwin time -l in ABBA order.
Mean wall time rose from 20.695 to 21.125 seconds (+2.1%). Peak RSS across
each pair was 489,422,848 and 477,331,456 bytes respectively. Instructions
averaged 144.31 and 144.32 billion. Two runs per build under concurrent
package checks do not establish a speed change. The motivation is correctness.
