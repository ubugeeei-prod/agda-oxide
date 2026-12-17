# Nested pair branches

[Controls](controls.tsv) compare Agda 2.8.0 with double checking and
ignored interfaces against the four evaluators. The copattern example
in copatterns_mixed_heads_test fails on 00934d27c with the interleaved
order (cp1) and succeeds when both first projections come first
(cporder). Both now pass. Cpwrong and cpwrong2 replace the path by a
constant endpoint, cpswap reverses it and cpincomplete omits a field.
All four remain rejected.

[Samples](runs.tsv) compare ep2 (00934d27c) with the branch rule in
cd4, before naming its candidate predicate. Both used release OxCaml
5.4.0+ox on an Apple M5 Pro, running
`ag2o check --jobs 1 --include . --diagnostics compact FILE` under
`/usr/bin/time -lp` from Cubical f92da774. Base denotes ZCohomology/Base,
Univalence denotes Foundations/Univalence. Both outputs matched.
Mean user time changed by +1.60% and 0%, peak RSS by -0.10% and
-0.31% and retired instructions by +0.022% and -0.045%. The runs
overlapped local builds. The short control takes 0.07 seconds.

Tracing the full Properties root now reaches isOfHLevel↑∙∙ past
both interleaved definitions. The process hit the external memory
guard when closing a transport. This run supplies no coverage credit.
