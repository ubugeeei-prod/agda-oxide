# Keeping the loop test and moving short tuples

Compare the [shared natural loop](../../../decisions/1199_loop_state.md)
before and after specializing a single split. Use Apple Silicon,
OxCaml 5.4.0+ox and Cranelift 0.134.0. The control uses the loop from
`9ea22385`. The candidate also includes the intervening checker changes.
The source check is outside the timed loops.

## JIT and portable execution

Use the [triangular number driver and commands](../2026_12_14_primitive_recursion/README.md).
For each source run the control then the candidate. Alternate backend
order within each run. Report median CPU milliseconds and OCaml bytes
over five pairs after warmup. Every sample checks all 16,384 results.
Process times on this shared host vary with concurrent checking work.

| Source | Backend | Preparation | Before ms / bytes | After ms / bytes |
| --- | --- | --- | ---: | ---: |
| Tail | Portable | Fresh | 108.193 / 147,024 | 92.764 / 147,024 |
| Tail | Portable | Reused | 114.790 / 131,568 | 95.818 / 131,568 |
| Tail | Native | Fresh | 10.915 / 194,416 | 9.681 / 190,416 |
| Tail | Native | Reused | 9.751 / 131,248 | 8.473 / 131,248 |
| Primitive | Portable | Fresh | 134.191 / 144,464 | 112.969 / 144,464 |
| Primitive | Portable | Reused | 131.517 / 131,664 | 111.536 / 131,664 |
| Primitive | Native | Fresh | 9.116 / 196,368 | 7.454 / 192,368 |
| Primitive | Native | Reused | 8.868 / 131,248 | 6.496 / 131,248 |

The native tail body shrank from 168 to 152 bytes
([before](control775_tail.csv), [after](candidate779_tail.csv)).
The primitive body shrank from 172 to 156 bytes
([before](control775_primitive.csv), [after](candidate779_primitive.csv)).
Both save 1,000 OCaml bytes per native preparation. The figures
exclude allocations in Rust and executable pages.

## Linked executable

Save the primitive source as `sum.agda` with module name `sum`.
Build with `ag2o build --nat -o sum sum.agda` and inspect the object
from `ag2o build object --nat sum.agda` with `size`. The text segment
shrank from 200 to 172 bytes. Run `./sum INPUTS` with comma-separated
decimal inputs 0 through 4095. After one warmup, run five consecutive
[pairs](aot.csv) with `/usr/bin/time -lp` and redirect standard output
to a regular file. Build 776 uses `ffc29073`. Build 779 adds decisions
1198 and 1199. The median instruction count fell from 353,130,450 to
269,378,577. Median peak RSS stayed at 1,409,024 bytes. These are
whole-process measurements excluding compilation.

All output files matched both builds of `ag2o run --nat INPUTS sum.agda`
byte for byte. The SHA-256 of the 4,096 lines was
`b943ed2201b7855799af269e32f5c1eba3c75b945398e92100d1b73e092da675`.
