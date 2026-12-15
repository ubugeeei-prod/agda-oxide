# Module application helpers

Compare with `95352b452`. Extracting all section helpers increased allocation
by 160 bytes on the successful applications and 24 bytes on both
rejections. Keep section parameters and registration with application.
All six inputs then retained the original allocation and verdicts.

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
| copies | 1260112 | 1260112 | 0.563 | 0.562 | -0.18% |
| extra | 1093344 | 1093344 | 0.412 | 0.412 | 0.00% |
| missing | 1092480 | 1092480 | 0.41 | 0.409 | -0.24% |
| fixity | 1155624 | 1155624 | 0.434 | 0.433 | -0.23% |
| chain | 2433912 | 2433912 | 1.418 | 1.424 | 0.42% |
| late_error | 2437608 | 2437608 | 1.391 | 1.403 | 0.86% |

Paired samples in milliseconds per check, before/after.

| Input | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| copies | 0.560/0.562 | 0.562/0.559 | 0.551/0.559 | 0.563/0.560 | 0.588/0.566 | 0.580/0.584 | 0.596/0.576 |
| extra | 0.407/0.416 | 0.412/0.408 | 0.408/0.409 | 0.409/0.411 | 0.413/0.412 | 0.431/0.425 | 0.426/0.414 |
| missing | 0.410/0.412 | 0.407/0.402 | 0.404/0.405 | 0.406/0.415 | 0.410/0.409 | 0.412/0.404 | 0.419/0.410 |
| fixity | 0.431/0.434 | 0.434/0.429 | 0.431/0.433 | 0.433/0.430 | 0.436/0.434 | 0.475/0.428 | 0.460/0.435 |
| chain | 1.418/1.432 | 1.396/1.385 | 1.395/1.427 | 1.388/1.416 | 1.428/1.424 | 1.478/1.424 | 1.437/1.416 |
| late_error | 1.400/1.403 | 1.380/1.349 | 1.366/1.403 | 1.373/1.398 | 1.402/1.440 | 1.391/1.403 | 1.416/1.402 |
