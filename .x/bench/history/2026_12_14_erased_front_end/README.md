# Erased front end against the HIR front end at `01ae97e23`

[Suite](../../natural/README.md) · [Samples](samples.csv) ·
[Decision 1354](../../../decisions/1354_native_erased_front_end.md)

Build `.x/bench/natural/natural.exe` with `--profile release` on top of
`01ae97e23`, with the seed-guard fix of the same commit as this record, on
a loaded Apple M2 Max, and run it with `--front-ends 31`. Each round
alternates the front ends. `lower_us` is the median of 16 lowerings to a
plan, `prepare_us` the median native preparation, both in µs.

| Program | Objects | HIR lower | Erased lower | HIR prepare | Erased prepare |
| --- | --- | ---: | ---: | ---: | ---: |
| factorial | identical | 1.8 | 8.8 | 145 | 161 |
| fibonacci_tail | identical | 2.8 | 10.3 | 149 | 184 |
| fibonacci_direct | identical | 2.7 | 12.1 | 284 | 335 |
| power | identical | 2.1 | 8.9 | 151 | 172 |
| sum | identical | 2.9 | 11.3 | 376 | 397 |
| series | identical | 4.1 | 12.3 | 434 | 445 |
| nested | identical | 4.2 | 13.2 | 571 | 584 |
| digit_sum | identical | 3.5 | 13.5 | 408 | 428 |
| runtime_division | identical | 1.5 | 9.0 | 196 | 206 |

Both front ends emit byte-identical host objects and native bodies for
all nine programs, so batches run the same instructions. The same holds
for all 177 backend test programs both accept and for the 39 objects and
CLIF dumps of the command tests.

Lowering costs 7 to 10 µs more per entry, three to six times the HIR
front end's. In native preparation, which Cranelift dominates, that is 2
to 4% of the median, within the noise of this host for the longer
programs. A profile of `Erase.lower` on `factorial` puts most of the cost
in lowering the program twice: the second pass erases datatypes that no
code inspects, which the JavaScript backend needs and native code does
not.
