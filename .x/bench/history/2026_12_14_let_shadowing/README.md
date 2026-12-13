# Sequential local bindings in logrel-mltt

The [nine additions](additions.tsv) bring logrel-mltt to 29 of 94
files. Merge them with the [previous inventory](../2026_12_14_congruence_endpoints/current.txt)
to get [2,864 of 9,424](current.txt) across 47 additional projects
(30.39%). Of the 75 files missing before the two fixes, 65 still
stop at `Definition/LogicalRelation/Irrelevance.agda` line 216.

Run the nine paths in table order with
`ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/logrel_mltt --include .x/fixtures/git/standard_library/src --eval-mode MODE FILES...`.
Reference, cached, native and projection results matched exactly with
780 definitions and no diagnostics. Agda 2.8.0 checked a module importing
all nine under `--safe --without-K`, registering the pinned libraries
with `--no-default-libraries --library=logrel-mltt`.

## Control with distinct names

Compare ag2o829 and ag2o830, differing only by the
[let change](../../../decisions/1241_let_shadowing.md), on Apple M2 Max
with OxCaml 5.4.0+ox. Generate `control.agda` with this prefix.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat; suc)
```

Append the following with N ranging from 0 through 599.

```agda
fN : Nat → Nat
fN n =
  let x = suc n
      y = suc x
      z : Nat
      z = suc y
  in z
```

Agda 2.8.0 accepted the control with double checking.
Run `/usr/bin/time -lp ag2o check --jobs 1 --no-libraries control.agda`
in alternating order, discarding one warmup pair. All outputs matched
on 2,400 definitions. In [eight pairs](samples.csv) both builds had
median wall time 0.02 seconds, user time 0.01 seconds and peak RSS
22,233,088 bytes. Median instructions rose from 208,322,461 to
208,764,003.5 (+0.21%).
