# Returning the UTF-8 validation offset

Compare d895efd9 with [decision 0907](../../../decisions/0907_validated_text.md)
on Darwin arm64 using the pinned OxCaml 5.4.0+ox development build.
Both validation libraries use `-O3 -zero-alloc-check all`.

## Validation of source bytes

[Native samples](validation.csv) link the original Text and Utf8 sources
as Before_text and Before_utf8 beside the candidate. Both Text paths use
the same unchanged Utf8.decode. Read each file once as bytes. Time
Text.of_string plus a physical identity check through Text.to_string.
On failure compare Invalid_utf8 offsets. Also measure the public Boolean
Utf8.valid on the same inputs. Check each result on every iteration.

Discard one warm-up pair then alternate order for seven pairs. Use
`Gc.full_major` before every batch. The table gives median Sys.time
nanoseconds per call. Gc.allocated_bytes deltas matched for every batch,
including exception allocations. Successful batches used 80 measurement
bytes regardless of iterations.

| Input | Text before | Text after | Utf8.valid before | Utf8.valid after |
| --- | ---: | ---: | ---: | ---: |
| Cubical.Foundations.Cubes.Subtypes | 38273.312 | 7717.042 | 7771.704 | 7707.395 |
| Cubical.Foundations.Cubes.Dependent | 32328.767 | 5306.849 | 5328.767 | 5282.192 |
| Data.Nat.Properties | 372000.000 | 125437.500 | 128609.375 | 124453.125 |
| Data.Rational.Solver | 2768.204 | 75.243 | 71.845 | 72.573 |
| abc | 25.906 | 20.864 | 17.724 | 17.820 |
| 1000 copies of λ界😀 | 18939.940 | 9249.249 | 9231.231 | 9240.240 |
| 8192 ASCII bytes | 30846.995 | 494.536 | 467.213 | 491.803 |
| Stray continuation before abc | 26.692 | 23.486 | 12.122 | 12.952 |
| Surrogate after 8192 ASCII bytes and λ | 30852.055 | 512.329 | 501.370 | 495.890 |

Text validation took 66.28% to 97.28% less CPU time on the module
files. Boolean validation took 5.26% longer on plain ASCII and 6.85%
longer on the early error. Other Boolean increases were at most 1.01%.

## Checker controls

Run `agx check --jobs 1 --include ROOT PATH` on Cubical b150186d or the
standard library 2a5a0dec src directory. Require exit zero, no diagnostics
and the exact checked path and definition count. Alternate fresh processes
after one discarded pair. Wall time includes launch and collection with
`/usr/bin/time -lp` on a shared machine. The checker does not use
Text.of_string for loading these files. Treat these [checks](checks.csv)
as compatibility controls.

| Module | Definitions | Pairs | Median elapsed ms | Peak RSS change | Instructions change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cubical.Foundations.Cubes.Subtypes | 24 | 5 | 941.716 → 946.326 | 0.00% | +0.00% |
| Cubical.Foundations.Cubes.Dependent | 18 | 5 | 262.822 → 262.574 | +0.59% | +0.01% |
| Data.Nat.Properties | 2099 | 5 | 389.482 → 380.909 | −0.09% | +0.00% |
| Data.Rational.Solver | 59 | 3 | 7548.749 → 7783.024 | +4.84% | +0.10% |

The Rational.Solver wall median rose 3.10%. The base executable ran
as `.tools/base` and the candidate as `_build/default/agda-oxide/bin/agx.exe`.
[Two further pairs](matched.csv) used the same candidate executable
copied to `.tools/next` to match the base path length. Both builds
then used 333–335 MB peak RSS and the candidate ran 0.40% and 1.18%
slower. The initial RSS increase did not reproduce under this control.

Both builds accepted this source at 481 steps. Renaming the module
wrong_offset and changing the expected 1 to 2 gave identical type errors
at 486 steps. Both builds reported resource exhaustion one step below
each threshold. Agda 2.8.0 with `--no-libraries --double-check` confirmed
the two verdicts.

```agda
module offset where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

f : Nat → Nat → Nat
f a b = a

good : f 1 2 ≡ 1
good = refl
```

## Discarded projection trial

Before testing text validation, a separate change unrolled Term.field_at
by four cells. A native [projection probe](rejected_projections.csv)
cycled through every field of prebuilt constructor values and checked
physical identity through Eval.project. Median CPU fell 20.67% for
32 fields but rose 16.41% for a single field. The [package checks](rejected_fields.csv)
showed no reliable instruction improvement and Rational.Solver peak
RSS increased 4.71%. The final builds use the original field lookup.
