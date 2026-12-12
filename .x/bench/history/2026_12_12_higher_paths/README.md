# Homogeneous path constructors

Compare the Darwin arm64 dev build at `0f4954c2` with the same build
plus the [constructor change](../../../decisions/0839_higher_paths.md).
The common input starts with the header in the
[square benchmark](../2026_12_12_square_constructors/README.md).
Append 64 copies of this block, replacing each 1 with the same number
from 1 to 64 within each copy.

```agda
data T1 : Set where
  base1 : T1
  loop1 : base1 ≡ base1
  square1 : (x y : T1) (p q : x ≡ y) → p ≡ q
```

Agda 2.8.0 accepted the input with double checking. Pass the file twelve
times per fresh `agx check --safe --jobs 1` process. Every pair had
byte-identical output with 256 definitions per input. Discard one warm-up
pair and alternate order over nine pairs under `/usr/bin/time -lp`.
[Samples](results.csv) give the following medians.

| Metric | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.08 | 0.07 |
| User seconds | 0.05 | 0.05 |
| Peak RSS in bytes | 21,807,104 | 21,512,192 |
| Instructions retired | 679,136,743 | 678,859,430 |

The instruction change is below 0.05%. Wall times vary by more than
their median difference. This control measures the existing one- and
two-dimensional checks. A cube changes verdict between builds.

## Closed squares

Repeat the same workload and procedure at `429f4d35` with and without
[closed squares](../../../decisions/0842_closed_squares.md). All pairs
had identical output. [Nine pairs](closed.csv) gave equal wall and
user medians (0.07 and 0.04 seconds). Median peak RSS changed from
21,299,200 to 21,266,432 bytes and retired instructions from 679,462,370
to 679,359,262. This is a control for existing path declarations.
