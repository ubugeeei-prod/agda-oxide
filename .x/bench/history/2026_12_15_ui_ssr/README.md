# Render imports in the compiled UI

[Decision 1711](../../../decisions/1711_server_rendering.md) separates
the renderer from the agreement and error proofs. Repeat the
[keyed edit workload](../2026_12_15_ui_compile/README.md) with the same
compiler and machine. Use `f0b19ef44` for the original in both trials.

| Trial | Pairs | First edit before / after (ms) | Next 60 before / after (ms) | Peak RSS before / after (KiB) |
| --- | ---: | ---: | ---: | ---: |
| Re-export | 12 | 57.921 / 55.822 | 635.676 / 634.577 | 101,624 / 102,096 |
| Direct | 14 | 78.720 / 89.377 | 798.105 / 845.899 | 103,920 / 110,552 |

These are medians from the [samples](samples.csv). Every edit gave the
expected item. Both trials had slower repeated edits in nine pairs.
In the direct version, median paired differences were +7.365 ms on the
first edit and +38.367 ms on the next 60, with repeated differences
ranging from −151.165 to +466.594 ms. The process measurements on
the shared machine leave the cause of the slowdown unresolved.

Importing render operations through `ui.ssr` added 17 forwarding functions
and grew the JavaScript from 267,025 to 269,826 bytes. Direct imports
from `ui.ssr_render` keep the original 293 functions and give 268,145 bytes.
All 1,120 extra bytes are the longer module name in generated identifiers
and comments. Replacing the 160 occurrences of `ssr_render` by `ssr`
reproduced the entire original JavaScript byte for byte.
