# Operator notation resolution

Compare with `d00b903b7`. Keep classification, alternate readings and the
primary resolver together. The six samples retain identical allocation
and verdicts. Time rose on both 300-operand chains, including the error
case whose diagnostic position is checked separately by the suite.

Use OxCaml 5.4.0-ox9 on an Apple M5 Pro. Link separate native executables
with `-O3 -opaque`. Warm each input once and collect the major heap.
Measure ten fresh checks per sample, including source construction
and structural result comparison. Alternate the process order for
seven pairs. Report allocated bytes per check and median CPU
milliseconds per check. The small increases are included.

The inputs cover four module applications with closed operators, an extra
argument, a missing delimiter, two infix precedences and a chain of 300
natural numbers with and without a final ill-typed operand.

| Input | Bytes before | Bytes after | ms before | ms after | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| copies | 1256728 | 1256728 | 0.617 | 0.587 | -4.86% |
| extra | 1090536 | 1090536 | 0.412 | 0.417 | 1.21% |
| missing | 1089672 | 1089672 | 0.435 | 0.422 | -2.99% |
| fixity | 1152384 | 1152384 | 0.474 | 0.458 | -3.38% |
| chain | 2431104 | 2431104 | 1.47 | 1.479 | 0.61% |
| late_error | 2434800 | 2434800 | 1.427 | 1.466 | 2.73% |

Paired samples in milliseconds per check, before/after.

| Input | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| copies | 0.625/0.649 | 0.717/0.731 | 0.617/0.576 | 0.573/0.583 | 0.584/0.591 | 0.571/0.580 | 0.653/0.587 |
| extra | 0.576/0.468 | 0.421/0.432 | 0.412/0.417 | 0.408/0.412 | 0.412/0.415 | 0.412/0.431 | 0.421/0.417 |
| missing | 0.474/0.435 | 0.435/0.448 | 0.406/0.447 | 0.406/0.422 | 0.407/0.401 | 0.470/0.413 | 0.442/0.421 |
| fixity | 0.531/0.507 | 0.439/0.532 | 0.474/0.432 | 0.485/0.458 | 0.436/0.435 | 0.449/0.460 | 0.492/0.445 |
| chain | 1.547/1.521 | 1.573/1.562 | 1.462/1.517 | 1.425/1.403 | 1.470/1.409 | 1.520/1.476 | 1.431/1.479 |
| late_error | 1.562/1.504 | 1.442/1.491 | 1.427/1.466 | 1.449/1.448 | 1.395/1.386 | 1.420/1.424 | 1.417/1.472 |
