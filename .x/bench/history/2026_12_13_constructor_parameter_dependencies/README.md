# Generalized constructor parameters

Compare Darwin arm64 development builds with OxCaml 5.4.0+ox at
`a5aeed6747eb4469ea8ab321477e447f5fe6f491` and with
[constructor target constraints](../../../decisions/0958_constructor_parameter_dependencies.md).

Both standard library v2.4 roots previously failed at
Reflection/AnnotatedAST.agda:115:17. Reference, native, cached and
projection modes now check Reflection.AnnotatedAST (78 definitions)
and Reflection.AnnotatedAST.Free (8). The
[upstream package check](../2026_12_12_package_coverage_9cc34da5/upstream.md)
includes both modules. A fresh Agda 2.8.0 check of Free and its imports
also passed in a copy of the pinned source and library descriptor.
The first run exhausted a 780 MiB GHC heap during import checking. The
retry reused the checked dependencies with a 2,200 MiB GHC heap limit.
agx used its ordinary checking limits throughout. These results establish
source acceptance.

## Matched controls

Measure `agx check --jobs 1` with `/usr/bin/time -lp`. Discard a warm
pair and alternate order for nine pairs, running the changed build
first on odd pairs. The upstream check ran concurrently.

- [Explicit targets](targets.csv) use `target_bench.agda` with
  `--safe --without-K`. Import Nat and Agda.Primitive (Level and
  lsuc). Declare variables `a : Level` and `A : Set a`. For i from 0
  to 11, declare `data Di {k : Level} : Set k → Nat → Set (lsuc k)`
  with constructors `cixj : A → Di {k} A j` for j from 0 to 11.
  Substitute decimal i and j, keeping x between them. Check 16 copies
  per process. Every output reports 156 definitions. Agda 2.8.0
  double-checked this input.
- [Imported workload](all.csv) checks Data.List.Relation.Unary.All once
  per process with the standard library include path (98 definitions).

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Targets wall seconds | 0.06 | 0.06 |
| Targets user seconds | 0.04 | 0.04 |
| Targets RSS bytes | 21,037,056 | 21,118,976 |
| Targets instructions | 601,102,852 | 600,013,173 |
| All wall seconds | 0.12 | 0.12 |
| All user seconds | 0.11 | 0.11 |
| All RSS bytes | 37,797,888 | 37,519,360 |
| All instructions | 988,589,954 | 989,073,868 |

Wall medians were unchanged. The explicit targets used 81,920 more
bytes of peak memory and All retired 0.049% more instructions.
