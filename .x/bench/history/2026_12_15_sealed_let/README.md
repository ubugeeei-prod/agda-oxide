# Checking let annotations in sealed bodies

Use a zero-argument Nat definition containing a local proof p of zero ≡ zero
by refl, returning zero. Give every enclosing definition a distinct name.
Repeat once inside abstract and once inside opaque for every index. Agda
2.8.0 double-checked both inputs. The before (npost, e65791e2f) and after
(opost) OxCaml 5.4.0+ox binaries checked identical definition counts with
check --jobs 1 --diagnostics compact. Each row below averages eight
alternating /usr/bin/time -lp pairs on a shared macOS host.

| Control | Wall seconds | User seconds | Mean RSS change | Instructions |
| --- | --- | --- | ---: | ---: |
| [125 pairs of definitions, 500 total](small.csv) | 0.025 → 0.03625 | 0.01 → 0.01 | −0.15% | +0.42% |
| [950 pairs of definitions, 3,800 total](batch.csv) | 0.245 → 0.24125 | 0.20875 → 0.215 | +0.21% | −0.09% |

Small-run wall time increased 45% and the larger workload took 3% more
user time. Wall and user time disagree, with 0.01 s timer resolution on
each process. No speedup is claimed.

## Cumulative package coverage

[Graded.Derived.Sigma](additions.txt) at fbe73619 reached 2,169 definitions
in each of reference, native, cached and projection on e65791e2f with
[1910](../../../decisions/1910_sealed_let.md). Use check --jobs 1
--diagnostics compact with the project and standard library 2a5a0dec src as
include roots. Agda 2.8.0 checked it with --no-default-libraries and the
two pinned libraries. Graded Type Theory reaches 272 of 472.

The [six new Scope roots](scope.txt) complete that project's 14 of 14.
[Decision 2021](../../../decisions/2021_generalized_metavariable_arity.md)
explains the local signature fix. The 56 independent checks cover the
manifest exactly, with identical output across all four modes per root.

The sorted union with the [previous ledger](../2026_12_15_graded_lists/README.md)
has 3,461 distinct paths, all in the pinned manifest of 9,424 paths.
