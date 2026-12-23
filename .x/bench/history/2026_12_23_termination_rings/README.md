# Termination of long rings of functions

Release builds of `ecec6b8e5` before and after the
[change](../../../decisions/3807_termination_rings.md), on a 32-vCPU testbox.

Each function calls the next one and the last calls the first. In "every call"
each call takes a constructor off. In "one call" only one of them does. In "two
arguments" each function takes one off either its first or its second argument.

| Functions | Every call, before | After | One call, before | After | Two arguments, before | After |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 60 | 0.02 s | 0.00 s | 0.02 s | 0.00 s | 0.05 s | 0.00 s |
| 120 | 0.27 s | 0.00 s | 0.28 s | 0.00 s | 0.00 s | 0.00 s |
| 300 | 0.00 s | 0.00 s | 0.01 s | 0.00 s | exhausted | 0.02 s |
| 600 | exhausted | 0.01 s | exhausted | 0.02 s | exhausted | 0.05 s |
| 1,200 | exhausted | 0.06 s | exhausted | 0.06 s | exhausted | 0.15 s |

A ring in which nothing descends is still rejected after closing the graph, as
a termination error up to 120 functions and as an exhausted budget from 300.
