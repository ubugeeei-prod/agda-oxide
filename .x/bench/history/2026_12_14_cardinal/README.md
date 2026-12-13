# Cardinal arithmetic on Cubical f92da774

Both original sources and the [previous 745](../2026_12_14_function_lines/checked.txt)
bring the lower bound to 747 of 1,257 (59.43%). Use
`ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/PATH`.
The umbrella module re-exports Base and Properties. Agda 2.8.0 also
checks both with the library flags. See the
[motive universe](../../../decisions/1142_cardinal_motive.md).

| Path | Definitions |
| --- | ---: |
| Cubical/Data/Cardinal/Properties.agda | 57 |
| Cubical/Data/Cardinal.agda | 0 |

The inference comparison uses two development builds on Apple
Silicon. Both include the same experimental retention of calls in
full-context solutions. Only test592 adds the cardinal level change.
All 745 earlier sources passed again on test592. Both new modules
and Structures.Pointed passed individually in all four evaluation
modes. The new modules also passed in reference mode without the
experimental retention change. The standard library replay passed
all 1,187 modules with unchanged warnings. The 139 project specifications
and proofs gave identical output across modes. The new MotiveLevels
example also passed Agda's safe double check.

## Explicit level control

Copy Properties to Explicit.agda, change the module name to Explicit,
add the library flags in an OPTIONS pragma and supply only the left
zero in AnnihilL as `𝟘 {ℓ}`. The output agrees on 57 definitions.
Warm both builds once and collect [eight pairs](pairs.csv), alternating
the order and starting with test592. Run each in a fresh process
using `/usr/bin/time -l ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT Explicit.agda`.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| test591 | 1.595 | 1.365 | 166,100,992 | 9,632,854,031.5 |
| test592 | 1.855 | 1.375 | 166,248,448 | 9,635,006,559.5 |

Wall time increased under concurrent load. Median user time rose by
0.010 s, peak RSS by 144 KiB and instructions by 0.022%.
