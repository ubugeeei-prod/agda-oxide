# Batch linked Cranelift arithmetic tests

The Cranelift test suite compiled and linked a C harness and ran the
resulting program for each word calculation. The signed and unsigned
comparisons, integral operations, and total unsigned division and
remainder cases now run their original inputs together within one linked
object per named case. A failure returns the position of the first input
that disagrees. Comparisons use subtraction to check their result.
Integer operations and division use inequality. Each batch verifies the
original expected words without relying on the operations under test to
decide whether they passed.

The separate object checks still exercise the signed ABI boundaries,
branch values, signed overflow, linker integration, and independently
produced objects from each domain. The rejection and resource-limit
checks still run through the original calls.

## Measurement

Run the original and candidate test executables from the same development
build directory on an Apple M5 Pro with the pinned OxCaml and C compiler.
Enable named-case output and count calls to the same host compiler with a
wrapper that forwards arguments and exit status. The first pair runs
original then candidate, and the second runs candidate then original.

| Pair | Version | Wall seconds | User seconds | System seconds | Host links | Seconds in cc |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | Original | 10.23 | 3.02 | 1.51 | 37 | 4.420241 |
| 1 | Candidate | 6.83 | 1.97 | 0.98 | 24 | 2.859133 |
| 2 | Candidate | 7.81 | 2.16 | 1.44 | 24 | 3.854402 |
| 2 | Original | 12.57 | 3.48 | 2.16 | 37 | 6.336718 |

All four runs exit successfully, report the same 28 named cases, and have
identical standard output. Every host link exits successfully. Average
elapsed time falls from 11.40 s to 7.32 s. The fixed link counts describe
the reduction in work even when elapsed time varies with local host load.

Changing the expected equality result in a scratch build made the
comparison test reject input 1. After restoring the original expectation,
the Cranelift native test target and formatting check passed.
