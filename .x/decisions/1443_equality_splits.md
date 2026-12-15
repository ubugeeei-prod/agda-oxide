# Delay equality splits until their endpoints are known

A pattern lambda in a let can receive an equality with a flexible
endpoint. For example the body uses the second projection of a pair,
which determines the hidden parameter of the function building it.
Check the lambda once the expected endpoint is known. The declaration
must still discharge the obligation if no use determines the endpoint.

An enclosing application can also delay instance search. In a split
on a sum with an equality as an argument, a pending instance may be
projected directly or block a definition that computes the projected
value. Inspect only the immediate arguments and check the identity of
the blocker against outstanding instance goals.

An earlier trial postponed every type mentioning a metavariable while
an instance was pending. It accepted an application of a postulated
index function where Agda 2.8.0 reported a stuck split. A projection
of a postulated call also stays rigid. Both controls now fail.
Direct projections and projections through a definition that splits
on the instance succeed. A branch returning the wrong index fails.
Agda --no-libraries --double-check and all four evaluators agreed on
these five examples. The pair test also covers both equality
orientations, a wrong constructor argument and an unsolved body.

The [heap checks](../bench/history/2026_12_15_heap_splits/README.md)
use original files. The first change moved Untyped/Properties from
757:29 to 849:13. Waiting for the projected instance resolved the
second split. Typed/Weakening remains a resource question.

## Equal-output control

Use the [reference command](../bench/history/2026_12_15_substitution_conversion/README.md#original-sources)
under /usr/bin/time -lp with pinned OxCaml and
Graded/Usage/Inversion.agda. All four reports agree on 1,208 definitions.

| Build | Elapsed s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| a5b7685d | 2.24 | 2.14 | 415924224 | 18741523454 |
| 8ac8bf28 | 2.24 | 2.15 | 415842304 | 18716143364 |
| 8ac8bf28 | 2.29 | 2.20 | 416088064 | 18711713087 |
| a5b7685d | 2.25 | 2.16 | 416120832 | 18708307142 |

Mean instructions fell 0.059%, user time rose 1.16% and mean peak
RSS fell 0.014%. These runs do not establish a speedup.
