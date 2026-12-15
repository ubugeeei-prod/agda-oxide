# Unary point clauses at path endpoints

[Decision 1244](../../../decisions/1244_nested_points.md) · [Cubical results](targets.csv) · [Differential cases](cases.csv) · [Paired runs](pairs.csv)

Use OxCaml 5.4.0+ox on Darwin arm64. Start with the development build
of d6767656 including concurrent changes to `heads.ml` (blob b97922c8)
and `nat_jit.ml` (blob 7d897d02). Recompile only `clauses.ml` with
the original flags and relink against the same compiled dependencies.
The baseline SHA-256 was
`b58cb4809d1ae5cc26f946aeb720b834e1ec4a731b5d17905f5848f3e3e6759e`.

## Cubical

Use [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
with its own library settings and default checking budgets.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include "$ROOT" "$ROOT/Cubical/Experiments/IsoInt/Base.agda" "$ROOT/Cubical/Experiments/IsoInt.agda"
```

Both d6767656 and the measured baseline rejected Base at 54:25.
Reference, cached, native and projection modes checked all 21
definitions and the public re-export with the change. The failing
baseline does less work and serves only to locate the diagnostic.

Agda 2.8.0 accepted the wrapper and Base from a fresh source copy
using `agda --no-default-libraries -i . Cubical/Experiments/IsoInt.agda +RTS -M600M -RTS`.
The cold run wrote both interfaces in 129.51 s at 504,709,120 bytes
peak RSS. A second check returned status zero.

The [previous inventory](../2026_12_14_descending_list/checked.txt)
had 799 modules. With the two additions above, the [new inventory](checked.txt)
covers **801 of 1,257** (63.72%). Rechecking 121 roots and import groups
at the default limits covered 826 entries, 801 distinct paths, with no
missing or unexpected files and no diagnostics.

## Independent checks

Use the [unary point test](../../../../agda-oxide/semantics/elab/clauses/clauses_test.ml)
with the module name matching the case. Run each through Agda 2.8.0
with `agda --no-libraries --double-check --ignore-interfaces -i . FILE`
and all four evaluators with one worker and compact diagnostics.
The CSV records exit codes. The candidate and Agda agree on all ten
cases. Both also accept the [clauses specification](../../../../agda-oxide/semantics/elab/clauses/clauses.agda),
which reports 588 definitions in all four evaluator modes.

| Case | Path or changed body relative to first |
| --- | --- |
| first | `inc (dec x) ≡ x` |
| last | `x ≡ inc (dec x)` |
| plain | `inc x ≡ x` |
| leftbad | `f (dec x) = true` |
| rightbad | Path from last and `f (dec x) = false` |
| loop | `f (point x) = f (point x)` |
| wrong | `f (cancel x i) = false` |
| both | `inc (dec x) ≡ dec (inc x)` |
| other | `dec (inc x) ≡ x` |
| self | `f (cancel x i) = f (dec x)` |

The leftbad and rightbad cases failed at i0 and i1 respectively.
The loop and self cases failed termination checking. Agda diagnosed
unequal terms for wrong while the candidate reported an unsolved
constraint. At 100 steps both builds returned resource status 3
for first. At 500 steps the baseline rejected the endpoint and
the candidate completed the check.

A separate depth probe uses `inc (dec (inc x)) ≡ x` with the same
point branches. Agda accepted it. The candidate rejected it at i0
with `f x != f (dec (inc x))`. The new rule takes one additional
step only when the inner constructor contains a bare variable.

## Equal output

Use a module named `spine` with the same prelude and datatype as
first. Replace the path by `inc x ≡ dec x` and repeat the function
signature and four clauses with names `f0` through `f255`. Agda
2.8.0 double-checked this input. Alternate the two executables in
fresh processes and discard one warmup pair.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --eval-mode reference --diagnostics compact spine.agda
```

All eight measured pairs gave byte-identical output with 261
definitions. The table gives medians.

| Build | Wall ms | User ms | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 10 | 10 | 20,234,240 | 146,373,108 |
| Changed | 10 | 10 | 20,226,048 | 146,806,690.5 |

Instructions increased by 0.30% on the common case. Both timings
are at the timer resolution.
