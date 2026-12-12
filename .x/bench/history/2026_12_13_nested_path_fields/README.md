# Nested path fields

Check `Cubical/HITs/SetQuotients/Properties.agda` with `agx check --include <root>`
on Cubical f92da774. Both Darwin arm64 development builds checked the same
312 definitions. Alternate fresh processes under `/usr/bin/time -lp` over
nine [pairs](checks.csv) after a warm-up pair. Functional checks ran concurrently.

| Median | d8f3e331 | [Nested path fields](../../../decisions/0931_nested_path_fields.md) |
| --- | ---: | ---: |
| Wall seconds | 0.54 | 0.54 |
| User seconds | 0.52 | 0.52 |
| Peak RSS bytes | 88,653,824 | 88,719,360 |
| Retired instructions | 4,805,517,759 | 4,805,849,047 |

Median peak RSS rose 64 KiB. Wall time was unchanged.
