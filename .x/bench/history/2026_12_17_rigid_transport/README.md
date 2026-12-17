# Transport under a point constructor

The [controls](controls.tsv) use a family F defined by cases on a natural
index n. The payload of wrap has type F n. Basic uses i0 and face a free
interval variable. Wrong substitutes another payload and drop omits
transport of the field. Agda 2.8.0 used ignored interfaces and double
checking. Both positive cases failed before this change.

The [runs](runs.tsv) compare ti1b (25e1ea7f1) and ep2 (rigid transport)
on Cubical f92da774 with release OxCaml 5.4.0+ox on an Apple M5 Pro.
Base denotes ZCohomology/Base and Maybe denotes Structures/Maybe.
Each process ran `ag2o check --jobs 1 --include . --diagnostics compact FILE`
under `/usr/bin/time -lp` from the Cubical root. Outputs matched exactly.

Mean user seconds fell 4.60% for Base and 1.69% for Maybe. Mean peak
RSS rose 0.032% and 0.154%, respectively. Mean retired instructions
changed by +0.006% and -0.012%. Two runs per build under shared load
cannot establish a speedup. The separate ZCohomology.Properties check
advances from line 394 to 553 and is excluded from the timing comparison.
