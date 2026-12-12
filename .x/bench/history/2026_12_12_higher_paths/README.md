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
