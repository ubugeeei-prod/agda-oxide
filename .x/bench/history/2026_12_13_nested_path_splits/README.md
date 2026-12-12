# Nested path splits and projections

Use Cubical at f92da774 with the library root on the include path.
Take lines 1–35 and 1–40 respectively of
`Cubical/HITs/PropositionalTruncation/Properties.agda` and change only
the module name to ObserveUnary and ObserveBinary. Run the development
agx check in fresh processes on macOS with /usr/bin/time -lp. Alternate
the two builds over nine pairs after one warmup pair. Each pair requires
identical stdout and success, including two and three definitions
respectively.

| Input | Build | Median wall s | User s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| [Unary](unary.csv) | baseline 07bd2078 | 0.47 | 0.45 | 74,973,184 | 3,981,072,237 |
| Unary | changed, nested path splits | 0.48 | 0.46 | 75,120,640 | 3,981,082,052 |
| [Binary](binary.csv) | changed, nested path splits | 0.46 | 0.44 | 75,005,952 | 3,997,250,550 |
| Binary | after, also open arguments between paths and projections | 0.46 | 0.44 | 75,038,720 | 3,990,883,932 |

These controls include imports. The first wall median increased by
one timer tick. The second pair exercises existing copatterns in the
imports. Neither comparison times a rejection against a successful check.

## Path inference at a stuck call

Repeat the ObserveBinary protocol with 87a27a3b and the rigid call
assignment change. [Nine pairs](rigid.csv) give a wall median of
0.45 → 0.46 s, user CPU 0.44 → 0.44 s, median peak RSS
75,399,168 → 75,366,400 bytes and 3,989,010,345 → 3,989,078,338
retired instructions. Retain the extra comparison for correctness.
The complete Properties file is excluded from the timing comparison
because only the second build accepts it.
