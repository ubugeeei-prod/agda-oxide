# Erased front end against the HIR front end at `01ae97e23`

[Suite](../../natural/README.md) · [Samples](samples.csv) ·
[Samples after the single pass](samples_single_pass.csv) ·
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

## After skipping the second pass

`Erase.lower` now records which datatypes a pass looks up when it decides
erasure. When the first pass looked up none of the datatypes the second
would erase, the second repeats it, so the first program is the result.
None of the nine programs needs the second pass. A second run on the same
loaded host, with `--front-ends 31`:

| Program | HIR lower | Erased lower | HIR prepare | Erased prepare |
| --- | ---: | ---: | ---: | ---: |
| factorial | 2.5 | 5.6 | 187 | 210 |
| fibonacci_tail | 3.2 | 5.1 | 157 | 157 |
| fibonacci_direct | 2.6 | 6.1 | 282 | 310 |
| power | 2.1 | 4.5 | 168 | 158 |
| sum | 3.1 | 6.7 | 424 | 413 |
| series | 3.9 | 7.1 | 463 | 457 |
| nested | 4.6 | 8.6 | 692 | 661 |
| digit_sum | 3.4 | 7.3 | 423 | 402 |
| runtime_division | 1.5 | 5.8 | 190 | 210 |

Lowering now costs 2 to 4 µs more than the HIR front end, about twice as
much, down from 7 to 10 µs. Native preparation is within the noise of
this host: the erased front end is faster on five programs and slower on
three. A profile of one pass puts 2.5 µs in `Erase.lower` itself, against
1.5 µs for the whole HIR lowering of the same program, so the remaining
gap is the cost of building the shared IR.

The `--front-ends` mode left the suite with the HIR front end in stage 5
of decision 1354. Run it at `3c96139c8` to repeat the first measurement.
