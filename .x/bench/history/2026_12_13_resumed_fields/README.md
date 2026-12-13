# Costs after sharing Cubical evaluation

[Resuming a field](../../../decisions/1024_resumed_fields.md), reading
single-slot meta bodies, constructing fields directly and avoiding
level temporaries all run in the ordinary evaluator. The default stays
reference. The [preceding measurement](../2026_12_13_common_evaluation/README.md)
isolates the larger change that made the semantic reductions common.

## End-to-end checks

Compare a26ea0a7 (base) with its shared evaluator and the new reductions
(tuned). Apply only the production changes from 9fc13493 and f688ce8a to
the baseline to exclude unrelated elaborator changes. Build both with
the same [measurement patch](../2026_12_13_common_evaluation/measure.patch)
and pinned OxCaml 5.4.0+ox, release profile on macOS arm64. Each fresh
CLI process checks one root with imports and one worker. Alternate order
after one unmeasured pair. Use separate wall medians of five measurements
and their relative change throughout. Cumulative OCaml allocation includes
startup and checking. It does not measure peak memory.

[Reference mode](end_to_end.csv) checked the exact same paths and
definition counts with zero family and native hits in both builds.
Summing process times within each round and taking the median of
the five totals gives 6.098 → 3.732 seconds (−38.8%) for these eight
roots. The five Cubical roots took 3.479 → 1.165 seconds (−66.5%).
The three standard library roots took 2.620 → 2.566 seconds (−2.0%).
Each root pays for its own imports. These totals describe this
selection and give more weight to longer checks.

| Root | Wall seconds | Change | Steps before | Steps after | Bytes change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Foundations.Cubes | 1.933 → 0.335 | −82.7% | 10,288,972 | 1,541,407 | −83.8% |
| Foundations.Cubes.Subtypes | 0.472 → 0.168 | −64.5% | 6,055,439 | 1,068,978 | −79.1% |
| Categories.Constructions.Slice.Base | 0.7497 → 0.3775 | −49.7% | 12,972,084 | 2,151,244 | −47.5% |
| Categories.Isomorphism | 0.206 → 0.162 | −21.2% | 2,642,794 | 1,012,794 | −19.4% |
| Foundations.HLevels | 0.121 → 0.123 | +1.4% | 568,504 | 453,253 | −8.2% |
| Data.Nat.Properties | 0.201 → 0.200 | −0.3% | 444,623 | 444,061 | −1.1% |
| Data.Bool.Solver | 0.269 → 0.258 | −4.1% | 661,370 | 660,490 | −1.4% |
| Data.Rational.Solver | 2.156 → 2.110 | −2.1% | 17,314,982 | 17,062,057 | −8.9% |

HLevels regressed slightly in wall time. Nat and HLevels change sign
when comparing medians of within-round ratios. Neither supports a
stable timing conclusion.

The [four-mode inventory](tuned_inventory.csv) used all 171 roots of
the [previous comparison](../2026_12_13_common_evaluation/initial.csv).
Each summary matched, and each root had exactly the same step count
in all four modes. Across the default checks, steps changed from
117,030,365 to 56,284,270 (−51.91%) and allocation from 55,365,941,464
to 41,130,357,832 bytes (−25.71%). Imports count once per root.
Use this inventory for counters only because verification ran concurrently.
The [negative driver](rejected.patch) compared all [55 rejected cases](rejected.txt)
in the Cubical, copattern, record and implicit argument fixture chapters.
Each mode returned status 1 with empty stdout and the same diagnostic
bytes as base in reference mode after removing the measurement line.
Matching summaries and failures does not establish term equivalence.

## Remaining work

Compare [the shared evaluator and two further variants](marginal.csv)
with reference mode throughout. The shared evaluator alone (common)
comes from the preceding measurement. The second stage kept all 171
step counts unchanged and cut a further 1.09% of cumulative allocation.
Of these roots, 170 allocated less and one was unchanged.

| Input | Common seconds | Tuned seconds | Additional slice patterns | Tuned bytes change |
| --- | ---: | ---: | ---: | ---: |
| Categories.Constructions.Slice.Base | 0.3873 | 0.3856 | 0.3765 | −2.06% |
| Foundations.Cubes | 0.3314 | 0.3290 | 0.3294 | −0.85% |
| Data.Nat.Properties | 0.2048 | 0.2043 | 0.2016 | −0.74% |
| Woset fixed progress | 2.4384 | 2.3869 | 2.3974 | −15.87% |

On the three completed controls the second stage changed median wall time
by less than 1%. The [extra patterns](nested.patch) handle binary
applications of variables or a unary global on a variable. They reduced
Woset bytes by a further 2.01% but slightly increased time there and
in Cubes. The Slice gain used only 0.08% fewer bytes. Keep the smaller
dispatch. Five rounds cannot resolve small changes reliably.

For the Woset row use upstream Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f
and the unmodified Relation.Binary.Order.Woset.Simulation source.
The observer interrupts the first full solution of meta 69116 at origin
11776 just before visit 10,600,001. Require 64,730 solutions, level 6,
depth 62 and resource status 3. Both common and tuned reach the cut
after 4,938,932 steps before entry and 15,539,506 inside it. Allocation
fell from 9,877,514,936 to 8,310,081,888 bytes. The cut counts semantic
visits and still includes the construction of the dependent term.

[Cached mode](cached.csv) already had the shared rules in base.
Woset took 2.513 → 2.442 seconds (−2.82%) to the same cut, allocating
15.86% less. Cubes took 0.3311 → 0.3304 seconds and Slice.Base took
0.3710 → 0.3768 seconds (+1.58%). The large reference gains do not
predict the same change for an already accelerated caller.

On the merged implementation at f688ce8a the uninstrumented development
checker also attempted the full upstream file with one worker and the
default reference configuration (100M step budget). It exited with
resource status 3. There is no successful completion time for this file.

## Other trials

Use the short runs below for allocation and work counts. They had two
or three measured rounds, sometimes during compilation. Compare only
within a pair.

* [Single-slot meta reads, constructor fields and shifts](fast_cmp.csv)
  reduced Woset allocation to 9.27 GB. [Adding both field shapes](chain_cmp.csv)
  brought it to 8.45 GB. One shape handles a field with its receiver
  already present in the body. The other resumes it from the first
  surplus argument.
* [Keeping just resumption](partial_cmp.csv) saved a traversal on
  calls without surplus and took 2.570 versus 2.623 seconds at the cut
  but allocated 1.30% more. [Removing level temporaries](levels_cmp.csv)
  brought the smaller dispatch to 8.31 GB. The final version also checks
  the arity while recognizing the pending field.
* In a separate [cached trial](dead_cmp.csv), fields used both field
  shapes without the other changes. Avoiding discarded meta results as
  well (dead) reduced allocation from 9.05 to 8.40 GB. The two time
  comparisons went in opposite directions. This added a second path for
  inspecting the solution, variable run and lambda body. Keep ordinary
  operand evaluation.
* [Activating bound sharing after 32 visits](early_cmp.csv) instead of
  256 reduced steps before the assignment. The assignment itself saved
  ten steps and allocated more overall. [Bypassing trivial leaves](leaves_cmp.csv)
  before incrementing the activation count increased Cubes from 1,541,407
  to 1,628,876 steps. Retain the existing activation rule.

The results suggest diminishing returns for these local reductions.
The main unresolved cost is traversing and retaining the first solution.
None of these partial checks establishes an end-to-end Woset speedup.

## Replay

Use a disposable checkout of a26ea0a7 with pinned submodules and the
[measurement patch](../2026_12_13_common_evaluation/measure.patch).
Copy the release executable after each build. Use the previous
[reference procedure](../2026_12_13_common_evaluation/README.md)
for common. For tuned apply both production diffs. The [additional
patterns](nested.patch) apply on top of tuned. Set UPSTREAM to the
upstream Cubical directory containing Cubical/Relation. The [diagnostic
driver](rejected.patch) uses the instrumented binaries.

```sh
git diff 9fc13493^ 9fc13493 -- agda-oxide/semantics | git apply
git diff f688ce8a^ f688ce8a -- agda-oxide/semantics | git apply
dune build --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe tuned.exe
ocaml -I +unix unix.cma measure.ml 5 reference slice,cubes,sub,iso,levels,nat,bool,rational ./base.exe ./tuned.exe
ocaml -I +unix unix.cma measure.ml 0 reference,projection,cached,native inventory ./tuned.exe
ocaml -I +unix unix.cma measure.ml 5 reference woset,cubes,slice,nat ./common.exe ./tuned.exe ./nested.exe
ocaml -I +unix unix.cma measure.ml 5 cached woset,cubes,slice ./base.exe ./tuned.exe
ocaml -I +unix unix.cma rejected.ml ./base.exe ./tuned.exe
```
