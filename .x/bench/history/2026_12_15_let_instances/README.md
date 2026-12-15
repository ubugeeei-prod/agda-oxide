# Instance introduction and Graded.Derived.Nat

The [previous ledger](../2026_12_15_binding_tail_coverage/README.md)
and [one additional module](additions.txt) give 3,501 unique paths in
the 9,424-module manifest. Graded Type Theory reaches 284/472.
At fbe73619 with standard library 2a5a0dec, Agda 2.8.0 accepted the
unchanged root. All four modes gave byte-identical compact reports
of 1,205 definitions with one job and default limits. The prior
diagnostic was a missing instance on the local tuple at 236:36.

## Shared let workload

With the Evidence record and use from the regression, bind pair of
type Σ Nat (λ _ → Nat) to zero , zero. Repeat the closed definition
useN = use (let x , y = pair in x) with result Nat under 240 fresh
names. Both versions checked 965 definitions with identical output
and the pinned Agda checker accepted the batch.

The [eight alternating pairs](let.csv) compare 0b78366be (lb) with
the new instance rule (lc) using the pinned development build,
macOS time -lp, one job and compact diagnostics. Mean user time
was 8.75 ms each. Mean wall time moved from 17.5 to 16.25 ms with
10 ms resolution. Mean instructions fell 2.56% and mean peak RSS
rose 0.25%. No timing claim follows from such short runs.
