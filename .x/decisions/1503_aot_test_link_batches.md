# Link more scalar AOT conformance cases per batch

The linked scalar test checks 10,080 natural and 3,250 Boolean programs.
Each one is checked against its Agda witness and JIT result, lowered to its
own native function, and called by a batch entry that compares every result.
The C harness links and launches one executable per batch, with three more
independent executable checks elsewhere in the same suite.

Use 1,024 cases per object. This reduces the generated corpus from 105 to 14
host links and executable launches. The builder still bounds the command
buffer and number of functions. Each case has its own emitted function and
result comparison within the batch.

Measure the complete six-case `lower_test.exe` using the pinned OxCaml
5.4.0+ox on an Apple M5 Pro with macOS 26.4.1. A temporary `cc` wrapper
records invocations and wall time inside the host compiler and linker,
with the command still delegated to the same Apple Clang 17.0.0.

| Cases per batch | Host links | Test wall time | Time inside `cc` |
| ---: | ---: | ---: | ---: |
| 128 | 108 | 240.155 s | 8.477 s |
| 1,024 | 17 | 27.725 s | 0.884 s |

Both runs exited successfully with identical output. Each row is one sample
on the same machine, with the shorter run overlapping part of the baseline
and other local work active. The host link count is independent of load.
The full AOT test alias, lint, and format checks pass.
