# Shared qualified views

Compare `dd2d1c5d` and [decision 0850](../../../decisions/0850_shared_file_aliases.md)
on Darwin arm64 using pinned OxCaml 5.4.0+ox and the Dune development profile.

In Lib.agda import Agda.Builtin.Nat and define x, y, z and a private hidden
with Nat values 1 through 4 in order. In module fin_bench start with
`open import Lib using (x)`. Repeat the pair below with suffixes 0 through
63. Agda 2.8.0 accepted this control and both agx builds reported 64
definitions for each copy.

```agda
import Lib as L0 using (y)
v0 = L0.y
```

Run fresh `agx check --jobs 1` processes with 16 copies of the path.
Alternate order, discard one warm-up pair and collect nine pairs with
`/usr/bin/time -lp`. The wall and user medians held at 0.03 s and 0.02 s.
Median peak RSS grew from 19,988,480 to 20,004,864 bytes. Median retired
instructions grew from 335,354,555 to 335,940,604 (+0.17%). Other jobs
ran concurrently. [Raw pairs](samples.csv)
