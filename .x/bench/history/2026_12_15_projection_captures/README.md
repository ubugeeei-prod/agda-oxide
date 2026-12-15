# Projection captures and 2-functors

The [previous 482](../2026_12_15_local_builders/categories.txt)
plus [these 2 modules](additions.txt) bring agda-categories to
[**484 of 502**](categories.txt) (96.41%).

[Decision 1453](../../../decisions/1453_projection_captures.md)

On 6c245808 the 2-Functor check exhausted its step budget after 33.94 s
with peak RSS 1,164,312,576 bytes. At dee1c264 (integrated as a6641fee)
the four modes checked one definition within the same default limit.
Grothendieck already passed in reference mode on the baseline (11.01 s
and 858,308,608 bytes). It gains coverage here because it had no entry
in the previous inventory. Its 1,128 definitions checked identically in
all four modes.

| Mode | 2-Functor s | Peak RSS bytes | Grothendieck s | Peak RSS bytes |
| --- | ---: | ---: | ---: | ---: |
| reference | 11.17 | 957333504 | 11.85 | 852983808 |
| cached | 10.32 | 957415424 | 9.16 | 853442560 |
| native | 9.09 | 957267968 | 9.22 | 853180416 |
| projection | 9.16 | 962904064 | 9.12 | 865189888 |

Run separately per file on the pinned compiler. For Agda 2.8.0 use
clean copies of the pins as c and s. Both original files passed with
a fresh target interface.

```sh
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include .x/fixtures/git/agda_categories/src \
  --include .x/fixtures/git/standard_library/src "$FILE"
agda --no-libraries --warning=noUnsupportedIndexedMatch --double-check \
  -i c/src -i s/src "c/src/$RELATIVE"
```

On Categories/2-Category.agda reference output matched (one definition).
In baseline, change, change, baseline order, user seconds were
4.66, 4.50, 4.94 and 4.48. Peak RSS bytes were 463765504, 464863232,
464814080 and 464142336. The control used 3.3% more mean user time
under concurrent load.

The [reference replay](replay.tsv) covers the other 19 paths. Use
the fixture column to identify files. The index is a local run label.
Four exhausted the checker budget and the external memory guard stopped
14 at approximately 5.5 GiB. These 18 remain unverified.

## Discarded readback experiments

On the same isolated build and reference command, switching ordinary
readback outside rewriting and capture to the face quotation policy
still reached 5,704,531,968 bytes for Construction/Properties/Functors.
The memory guard also stopped the following trials using static and
readback call checks for termination expansion.

| Module | Peak RSS bytes |
| --- | ---: |
| Category/Complete/Properties/SolutionSet | 5703319552 |
| Diagram/End/Parameterized | 5648154624 |
| Bicategory/Construction/Spans/Properties | 5733679104 |

In SolutionSet, traces showed repeated expansion of specialized signatures
during module application, termination analysis and full renaming.
Reusing checked local receiver syntax and sharing readback during identity
renaming in the same query reduced the observed memory footprint to
3,670,605,824 bytes but still exhausted the step budget. Ran also exhausted
the budget in both renaming trials. Earlier failure cannot establish a
speedup. No experimental variant was retained.
