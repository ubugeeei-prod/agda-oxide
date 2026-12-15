# Operand observation

[Evaluator](../../../../agda-oxide/semantics/core/eval/eval.ml) · [Decision](../../../decisions/1353_operand_type.md)

The second step of stage 4 of the operand split. Every pattern that looks
through an operand now matches an observed value, spine or field list, or
forces the one operand it reads. The observing functions still return
their argument. Release builds of `8b49c17dd` with and without the change,
on a loaded arm64 macOS machine. Both executables have a `__TEXT` segment
of 9,551,872 bytes; the `__text` section is 1,240 bytes smaller with the
change, because `Context.fresh_meta` is no longer inlined into its
callers. Each row gives the minimum of three runs, interleaved with the
other build, and the peak footprint of that run in MiB.

| Input | Without, instructions | With, instructions | Change | Peak footprint (MiB) |
| --- | ---: | ---: | ---: | ---: |
| `Cubical.Data.Int.Properties` | 49,388,429,013 | 49,468,041,968 | +0.16% | 368.8 → 377.9 |
| `Cubical.Algebra.AbGroup.Base` | 46,363,650,748 | 46,317,136,134 | −0.10% | 380.8 → 364.8 |
| `Cubical.Foundations.Prelude` | 184,872,743 | 184,836,540 | −0.02% | 17.5 → 17.4 |
| LIS with the duplicated clause | 81,348,611 | 81,429,910 | +0.10% | 13.7 → 13.7 |
| `Dup1000` | 54,356,609 | 54,322,923 | −0.06% | 8.7 → 8.8 |

A second set of three LIS runs gave −0.14%, so that row is within
run-to-run variation. `Int.Properties` with `OCAMLRUNPARAM=o=120` retired
50,954,014,864 instructions without the change and 51,000,341,093 with
it, +0.09%, over three runs each; the peak footprint was 338.1 and
340.8 MiB. Builds that print `Gc.quick_stat` at exit showed 43,673 fewer
minor words, −0.005% of 876,605,141, and 122,491 more promoted words,
+0.11%. The peak footprint at a fixed space overhead moved by −8 MB at
`o=100` and +12 MB at `o=150` on the first build of this change, so it
follows the phase of the major collector rather than the change. Checking
the operands of a left addition before its head, as before the change,
did not reduce the `o=120` count.

## Differential

The 28 Cubical modules of the
[stage 1 differential](../2026_12_14_operand_type/README.md) gave the same
first line and exit status with both builds: 24 checked and 4 failed. The
total instruction ratio over the 24 checked modules was 1.0009, and the
total peak RSS ratio was 0.9990.

## Variants

The final change also forces only the carrier in the composition arm of
`project`, where the measured build observed every projected `hcomp`
value. Two more interleaved rounds of `Int.Properties` at `o=120` put
both builds 0.08% to 0.10% above the baseline. So did a build that
inlined `Context.fresh_meta` again, whose `__TEXT` segment grew by one
16 KiB page. The remaining 0.1% is not in the three changed hot sites.
It matches the shift in promoted words above.
