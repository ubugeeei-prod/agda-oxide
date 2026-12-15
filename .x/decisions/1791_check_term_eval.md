# Use Term and Eval directly in the checker, CLI and HIR dump

The checker exposes term types to its callers and performs evaluation when
a caller requests a normal form. Name those types with `Term` and the
evaluation operations with `Eval`. The CLI selects a `Term.eval_mode`,
and the HIR dump reads terms and formats literals. Each needs only
`agx-semantics.term` for those operations. The checker also declares
`agx-semantics.eval`. This keeps the module that owns each operation
visible at the call site. Clients can still use the `Core` re-exports.

## Compatibility

At `51eda6bee` and with this change applied, the three scoped Dune
`runtest` aliases passed the same 209 cases. A separate client compiled
against both interfaces using `Check.run ~eval_mode:Core.Native`,
`Core.term * Core.definition` for `Check.Hir.compiled_definition`, the
shared pair for `Check.Hir.definition`, and `Core.value option` for
`Check.Hir.normal_form`.

The three owned fixtures `identity`, `nat` and `recursive_nat` gave
byte-identical output across builds for each of `reference`, `cached`,
`native` and `projection` with `ag2o check --jobs 1 --eval-mode`.
The HIR dumps of those fixtures, `solvable_metas` and
`irrelevant_definitions` also matched byte for byte.

## Cost

Using OxCaml 5.4.0+ox on macOS arm64, disassembly of the six affected
production objects differed only in 16 load offsets in `Check_request`.
The [CLI workload](../bench/history/2026_12_15_cli_split/README.md)
ran in 16 pairs of fresh processes, alternating which build ran first.
Each process checked 600 roots, exited successfully and wrote identical
output with SHA-256
`9b427739e69d79af9e94a03f22e1d0fc41b1920d0f7540108e57e80abc386840`.

| Build | Median wall (s) | Median CPU (s) | Median peak RSS (bytes) |
| --- | ---: | ---: | ---: |
| Before | 0.385 | 0.36 | 20,963,328 |
| After | 0.380 | 0.36 | 20,856,832 |

Wall time rose in seven pairs and fell in nine. The median paired
CPU change was zero. The shared host leaves small timing differences
unresolved. Peak RSS fell in all 16 pairs.

<details>
<summary>Raw samples from /usr/bin/time -lp, before first on odd pairs</summary>

```csv
pair,before_wall_s,before_cpu_s,before_peak_bytes,after_wall_s,after_cpu_s,after_peak_bytes
1,1.08,0.36,20971520,0.37,0.36,20873216
2,0.34,0.32,20987904,0.32,0.32,20856832
3,0.35,0.34,20955136,0.50,0.45,20856832
4,0.58,0.45,20955136,0.48,0.44,20889600
5,0.68,0.53,20987904,0.46,0.38,20889600
6,0.43,0.37,20971520,0.42,0.38,20856832
7,0.40,0.37,20971520,0.41,0.37,20824064
8,0.43,0.37,20971520,0.39,0.36,20856832
9,0.49,0.40,20971520,0.45,0.37,20889600
10,0.41,0.37,20938752,0.48,0.45,20905984
11,0.37,0.36,20971520,0.30,0.28,20840448
12,0.24,0.23,20873216,0.36,0.35,20840448
13,0.22,0.22,20873216,0.27,0.26,20824064
14,0.21,0.21,20840448,0.23,0.22,20807680
15,0.22,0.21,20856832,0.27,0.26,20840448
16,0.28,0.28,20938752,0.25,0.25,20889600
```

</details>
