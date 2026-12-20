# Infer the domain of a map with a pair pattern

Graded Type Theory's `Substitution/Introductions/Lift.agda` uses a
pair of maps with an overloaded constructor in a pattern lambda.
The reference checker on c9bb517ae refused the pattern at 127:12.
Checking the composition's other operand first gets to a separate
dependent index at 129:11. Both runs were incomplete.

The reduced composition and two errors agree with Agda 2.8.0
with double checking. All four evaluators accept the map and reject
both a lambda in a natural field and a non-record pattern binder.
The related native suites passed 649 cases with the lint audit.

[Alternating runs](controls.tsv) use the pinned OxCaml release
profile on Equality's `src/Function-universe.agda`, one process and
one job per run in reference mode. A is the earlier checker and B
adds operand scheduling. All eight checked 1,495 definitions.
Mean user CPU rose from 3.063 to 3.123 s under concurrent load.
Peak RSS was 276,463,616 and 276,070,400 bytes respectively.
The change addresses inference and makes no speed claim.
