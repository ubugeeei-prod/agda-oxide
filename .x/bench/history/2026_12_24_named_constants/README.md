# Naming large constants in solutions

[Decision 3852](../../../decisions/3852_named_constants.md). Release builds on a
32-vCPU testbox (AMD EPYC). `x n : T n` and `p : E (x n) (x n)`, where
`T n = P (T (n - 1)) (T (n - 2))`:

| Levels | Steps before | Steps after |
| ---: | ---: | ---: |
| 16 | 19,042 | 1,218 |
| 20 | 128,616 | 1,266 |
| 24 | 878,996 | 1,314 |

The same type written as the index of a data type (`data E (a : T n) : T n → Set`)
improves from 1,364,636 to 486,878 steps at 24 levels and still grows
exponentially.

Real files, against the build before the change: 211 files with equal output on
every file that finished under both, and the same peak memory. Over 24 files the
instruction count changed by +0.08% (geometric mean, −0.07% to +0.59%). The two
largest increases are extra marking by the garbage collector; the checker's own
functions did not change.
