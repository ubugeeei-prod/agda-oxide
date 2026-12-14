# Runtime division from a floating estimate

[Decision 1306](../../../decisions/1306_estimated_division.md) · [Linked samples](linked.csv) · [Suite samples](suite.csv)

## Procedure

Build `agda-oxide/bin/ag2o.exe` and `.x/bench/natural/natural.exe` with
`--profile release` at `3989ad92` (before, restoring division) and with
this change (after). The host was a loaded Apple M2 Max with OxCaml
5.4.0+ox and Cranelift 0.134.0.

`runtime.agda` divides each input n by (n mod 10) + 1, as in the
[runtime division record](../2026_12_14_runtime_division/README.md).
`literal.agda` divides by the literal 10 and is the control. Both take
the inputs 0, 1,000,003, …, 4,095 × 1,000,003. Every run matched its
expected output byte for byte. Link both with `ag2o build --nat -o`,
warm once and run eight alternating rounds in each order under
`/usr/bin/time -lp`. Run `ag2o run --nat` six times per build in
alternation. Then run the [natural suite](../../natural/README.md) with
`--rounds 5` in the order before, after, after, before.

## Objects and code

| Program | Before object bytes | After object bytes |
| --- | ---: | ---: |
| runtime | 3,536 | 576 |
| literal | 456 | 456, identical |

The new AArch64 sequence contains no division instruction and no trap
site. The suite's native `runtime_division` body fell from 3,176 to
220 bytes.

## Linked executables and the JIT command

| Program | Path | Before | After | Change |
| --- | --- | ---: | ---: | ---: |
| runtime | linked, instructions | 23,700,306 | 20,777,265 | −12.33% |
| literal | linked, instructions | 20,086,496 | 20,303,418 | +1.08% |
| runtime | `ag2o run`, instructions | 92,842,276 | 60,075,193 | −35.29% |
| runtime | `ag2o run`, peak bytes | 6,619,544 | 5,759,384 | −12.99% |

Linked runs were dominated by parsing and printing the large inputs.
Relative to the literal control in the same build, division by a
runtime value cost 3,613,810 extra instructions before and 473,847
after, 86.9% less. Linked peak memory was 1,081,656 bytes in all
four configurations.

## Natural suite

| Program | Build | Native prepare µs | Native ns/input | Portable ns/input |
| --- | --- | ---: | ---: | ---: |
| runtime_division | before | 3,106; 2,851 | 204.7; 199.9 | 32.7; 32.1 |
| runtime_division | after | 505; 321 | 32.0; 36.5 | 32.3; 30.9 |
| digit_sum | before | 519; 471 | 5,283; 5,256 | 76,504; 75,288 |
| digit_sum | after | 481; 449 | 5,301; 5,236 | 77,586; 75,067 |

Each cell gives the first and second run. Native runtime division now
matches the portable evaluator's hardware division. The literal-division
control stayed within 0.4% on native code.
