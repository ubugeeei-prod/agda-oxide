# Dotted hidden patterns

Compare `ff0fa3d9` with the changed pattern decoder on the pinned
standard library. Each fresh process ran `agx check --jobs 1 --include
$src $src/Data/Nat/Properties.agda`, with $src the library source root.
All produced identical stdout (2,099 definitions). After one warmup pair
alternate the order of the next nine pairs. [Raw results](control.csv)
come from macOS `/usr/bin/time -lp` with the workspace OxCaml switch.

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.39 | 0.39 |
| User seconds | 0.36 | 0.36 |
| Peak RSS bytes | 95,617,024 | 95,731,712 |
| Instructions | 3,285,028,241 | 3,285,047,446 |

Wall and user times were unchanged at timer precision. Peak RSS rose
by 114,688 bytes and instructions by 19,205, both within the spread.
