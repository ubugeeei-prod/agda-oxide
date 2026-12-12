# Open natural addition

Compare Darwin arm64 OxCaml 5.4.0+ox development builds at
`dd4b10641d888ef7b250a21fbd6ef3a50eeb82e1` and with
[suspended prefixes](../../../decisions/0951_open_natural_addition.md).
Use `/usr/bin/time -lp` on `agx check --jobs 1`. Discard a warm pair,
then alternate order across nine pairs starting with the changed build.
All processes exited successfully with matching definition counts.

- For [offsets](offsets.csv), use the
  [OffsetType example](../2026_12_13_package_coverage_81e9a119/README.md#systemclock)
  as module `offset_bench` with 512 in place of the billion. Repeat the
  signature and proof as use0 to use31. Pass the same file 16 times.
  Every input reports 36 definitions.
- For [ordinary arithmetic](properties.csv), check Data.Nat.Properties
  once per process with the v2.4 source include path. It reports 2,099
  definitions.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Offset wall seconds | 0.10 | 0.04 |
| Offset user seconds | 0.08 | 0.02 |
| Offset RSS bytes | 19,857,408 | 21,004,288 |
| Offset instructions | 1,013,565,482 | 367,198,042 |
| Properties wall seconds | 0.38 | 0.39 |
| Properties user seconds | 0.35 | 0.36 |
| Properties RSS bytes | 96,075,776 | 95,830,016 |
| Properties instructions | 3,141,835,232 | 3,144,180,694 |

The offset case uses more peak memory. Ordinary checking retired 0.075%
more instructions with a 0.01 second increase in median wall time.

## Correctness

Both original roots exhausted the baseline. With the patch, reference,
native, cached and projection modes each checked System.Clock (18
definitions) and reached the same instance ambiguity in Test.Golden.
The unmodified OffsetType (5 definitions) and the benchmark also pass
Agda 2.8.0 with `--safe --without-K --double-check`.

For open variable n and positive k, both checkers verified
`k + n ≡ suc ((k - 1) + n)` and the corresponding predecessor
equation at k = 128. They rejected offset drift, different variables,
equality to the closed prefix, and reversing addition's operands or
recursion argument. The four agx modes agreed at a billion and accepted
the successor step at the largest 128-bit natural. Direct large open
equations in Agda were stopped for memory use, so the oracle comparison
uses 128. The native tests also check depth, fuel, typed conversion and
the closed result after substitution.
