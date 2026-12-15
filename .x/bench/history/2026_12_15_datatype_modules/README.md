# Datatype declaration and face checks

Compare the native Dune development test executable built at `6d73abe29`
with the same executable after splitting the implementation and suites.
The pinned compiler on macOS arm64 ran the same 82 cases, including
constructor sort failures, path applications and cubes. The progress
traces with `AGX_TEST_PROGRESS=1` matched byte for byte.

Use `/usr/bin/time -lp` on each binary with normal output, alternating
which runs first in each of the [22 pairs](samples.csv).

| Measurement | Baseline median | Split median | Larger after split |
| --- | ---: | ---: | ---: |
| Elapsed seconds | 0.17 | 0.16 | 8/22 |
| User seconds | 0.165 | 0.15 | 8/22 |
| Retired instructions | 1,478,624,807.5 | 1,477,989,385 | 5/22 |
| Peak footprint in bytes | 15,450,472 | 15,581,568 | 22/22 |

The median paired change was zero for elapsed and user time, −0.032%
for instructions and +0.95% for peak footprint. The footprint includes
all six test modules. The measurements do not isolate the cost of the
production code or establish a speed gain on other inputs.
