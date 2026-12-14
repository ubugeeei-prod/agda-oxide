# Natural program suite at `cdb7030d`

[Suite](../../natural/README.md) · [Samples](samples.csv)

The first run of the suite. Build `.x/bench/natural/natural.exe` with
`--profile release` at `cdb7030d` on a loaded Apple M2 Max with OxCaml
5.4.0+ox and Cranelift 0.134.0 and run it with `--rounds 15`. Every
batch matched its reference. Each cell is a median of 15 rounds. A
batch is 4,096 inputs.

| Program | Native prepare µs | Native ns/input | Portable prepare µs | Portable ns/input | Body bytes | Object bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| factorial | 473 | 33.3 | 11 | 357 | 140 | 504 |
| fibonacci_tail | 429 | 89.9 | 19 | 1,274 | 124 | 488 |
| fibonacci_direct | 469 | 99.2 | 18 | 1,780 | 180 | 536 |
| power | 448 | 40.0 | 15 | 267 | 144 | 504 |
| sum | 445 | 3,709 | 20 | 65,787 | 124 | 488 |
| series | 501 | 4,850 | 25 | 81,655 | 188 | 544 |
| nested | 638 | 3,506 | 21 | 46,522 | 312 | 688 |
| digit_sum | 482 | 5,299 | 22 | 76,033 | 156 | 520 |
| runtime_division | 3,052 | 205 | 12 | 32.7 | 3,176 | 3,536 |

Native code ran 6.7 to 17.9 times faster than the portable evaluator
on the eight loop programs. Preparing native code cost 430 to 640 µs,
compared with 11 to 25 µs for the portable plan. On each of these
programs a single batch saved more time than native preparation cost.

`runtime_division` is the exception. The trap-free restoring sequence
of [decision 1297](../../../decisions/1297_runtime_division.md) took
205 ns per input, 6.3 times the portable evaluator's hardware division.
Its 3,176-byte body also took 3.05 ms to prepare. A faster trap-free
division is an open question.
