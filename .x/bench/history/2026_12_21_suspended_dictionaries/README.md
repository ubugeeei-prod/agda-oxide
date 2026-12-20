# Recognize a suspended instance by its checked head

Compare aca3e683a (A) with the [change](../../../decisions/2920_suspended_dictionaries.md) (B). Use the suspended
case from `instances_witness_test.ml` with `--no-projection-like`,
a depth of 17 and a nine-field record. In the release build, run
`check --jobs 1 --eval-mode reference --diagnostics compact --no-libraries`.
Agda 2.8.0 with `--double-check` accepts the example.

All [eight checks](controls.tsv) report 19 definitions.
Maximum RSS fell from 47,235,072 to 16,531,456 bytes. Retired
instructions ranged from 935.8 to 939.4 million for A and 50.9 to 57.8
million for B. User time for B was below the timer resolution. The
first B run took 0.30 s wall time, slower than every A run.
These are measurements of a reduced example. The real logrel-MLTT
completeness check still reaches the local memory guard.
