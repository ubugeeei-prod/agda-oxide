# Importing literate modules

On Apple Silicon with OxCaml 5.4.0+ox, compare b723d40f with the
[literate reader](../../../decisions/1059_literate.md) before the separate
Triangular fix. Check Cubical f92da774 HITs/FiniteMultiset/Properties and
HITs/S2/Base together with `--jobs 1 --eval-mode reference --diagnostics compact`
and the checkout as the include root. Both runs reported 52 and 4 definitions
with identical output. One warmup pair preceded [eight alternating pairs](pairs.csv).

| Median | Before | Literate import search |
| --- | ---: | ---: |
| Wall seconds | 1.155 | 1.200 |
| User seconds | 1.035 | 1.080 |
| Peak RSS bytes | 96,157,696 | 130,457,600 |
| Retired instructions (billions) | 7.519 | 7.569 |

The new search probes other supported suffixes even when the first file
exists, so a second source in the same root cannot silently shadow it.
Instructions rose by 0.67%. Wall time and peak RSS also rose in this run.
The measurements include process startup, parsing and imported modules.
They do not isolate the cause of the RSS difference.

## Standard library replay at b723d40f

Reference, native, cached and projection each checked 1,187 of 1,187
standard library v2.4 files. All four stdout streams had SHA-256
`fa0c5a0b2074d30745f7076dd939740a55e10faa389f9e3cbabd2998a0505d61`.
The warning streams also agreed.

## Clause notation

With Triangular fixed and the literate reader enabled, repeat the same
[paired trial](notation.csv) before and after [clause notation](../../../decisions/1061_notation_patterns.md).
Outputs matched. Wall medians were 1.050 and 1.025 seconds, user 0.990
and 0.965 seconds, RSS 130,449,408 and 130,482,176 bytes, instructions
7.5630 and 7.5634 billion. These differences do not establish a speedup.
