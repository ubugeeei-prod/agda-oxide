# Checking nested point computations

Compare the development executable at 1e1d0719 with the nested point
change on eb6076ae. The intervening commits changed documentation and
the dashboard input. Use the pinned OxCaml on Darwin arm64 and the
default reference evaluator. Check a common dependency with a higher
inductive split. Each process checks all imports as well.

```sh
d=.x/fixtures/git/cubical
agx check --include "$d" "$d/Cubical/Data/NatPlusOne/MoreNats/AssocNat/Base.agda"
```

Discard the first pair and alternate order for seven pairs measured
with `/usr/bin/time -lp`. The output matched byte for byte for every
pair, including the count of 11 definitions. The [samples](checks.csv)
give the following medians.

| Build | Wall (s) | User (s) | Peak RSS (bytes) | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 0.23 | 0.21 | 50,528,256 | 1,913,383,557 |
| Changed | 0.23 | 0.22 | 50,528,256 | 1,916,380,400 |

Wall time and peak RSS stayed flat. User time increased by one timing
unit and the median instruction count rose by 0.16%. The downstream
Properties module changed from rejection to acceptance and is excluded
from this timing comparison.
