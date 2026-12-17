# Matching function patterns headed by a postulate

Repeat the [chapter 40 controls](../2026_12_17_set_rules/README.md) with
9422fceeb (set_rules) and the new matcher (rigid) on the same pinned
release compiler. The 500 output lines agreed in all four processes.
[Darwin time -l](controls.tsv) measured 0.53 s twice before, 1.15 s
then 0.53 s after. Both candidate samples used 0.31 s of user time,
as did the baseline. Maximum RSS over each pair rose from 26,902,528
to 26,984,448 bytes. The first candidate run took longer in wall time.
These controls exercise the existing rules and do not estimate the
cost of matching a previously unsupported pattern.
