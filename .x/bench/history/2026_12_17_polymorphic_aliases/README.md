# Inferring the full type of a bare alias

On Apple M5 Pro, compare release builds of 80a112acb (pla1) and the
alias change (gal3) with the pinned OxCaml toolchain. Run the reference
checker with one job, compact diagnostics and the default step limit.
Use /usr/bin/time -lp and compare identical successful output.

[Controls](controls.tsv) use Cubical f92da774d and --include . at its
root. Each row below compares means from two runs per build in ABBA
order. Short samples on a shared host cannot establish a speedup.

| Module | Wall | User | Peak RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| ZCohomology.Properties | -2.27% | -2.43% | +0.33% | +0.06% |
| Algebra.Group.GroupPath | +0.15% | -0.15% | +0.60% | +0.28% |

[Alias workload](aliases.tsv) declares the identity function
`use : Nat → Nat` and 512 pairs of declarations `fN : _` and
`fN = use`. This exercises the new lookup even when no implicit
parameter is present. All eight runs checked 513 definitions in
0.01 seconds at the timer's resolution.
