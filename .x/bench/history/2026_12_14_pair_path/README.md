# Inferring a line on reconstructed pairs

[Decision 1271](../../../decisions/1271_pair_path.md) · [Addition](additions.txt) · [Target](targets.csv) · [Controls](cases.csv) · [Regressions](regressions.csv) · [Prefix](prefix.csv) · [Repeated inference](pairs.csv)

The [807 checked files](checked.txt) now cover at least 64.20% of
1,257 upstream sources. This includes the [previous 806](../2026_12_14_torus_path/checked.txt)
and QuoQ.Properties. Its parent module imports other unchecked files
and remains outside this count.

## Builds and target

Use [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
with its own library flags. The measurements used OxCaml 5.4.0+ox on
Darwin arm64. Relink against the same development objects for both
builds, changing only the unifier. The build was based on 29079cd7
with concurrent JIT and elaboration work.

| Build | SHA-256 |
| --- | --- |
| Baseline | `44d77d44008024bc509e5fa189f4a181edad6dc27a06645b6ec235a5701b8a25` |
| Changed | `8156fabcb6b2c546afd6c81f2670d684d61e06401747247ca5734125a3e388e0` |

Use the file in additions.txt and default resource limits. Run Agda
2.8.0 from the library root.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include "$ROOT" "$ROOT/$FILE"
agda --no-default-libraries -i . "$FILE"
```

The reference baseline stopped at 123:10 with an unsolved implicit.
The changed build checked all 99 local definitions in all four modes,
and Agda accepted the file. The different work makes the full target
unsuitable for comparing speed. The changed reference build also
checked Torus.Base, Torus, Papers.Synthetic and James.Inductive.Coherence.

## Differential checks

Use the [elaboration test](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
for reconstructed pairs with its prelude, `--safe --cubical` and the
case name as module name. Run the checker on each file separately
without the package include, and run
`agda --no-libraries --double-check --ignore-interfaces -i . FILE`.
The table identifies the isolated variants. The CSV records exit codes.

| Case | Input |
| --- | --- |
| pair | The line at the loop l |
| rev | Reverse the equation in pair |
| bare | Pass x directly to p in pair |
| badleft | Replace l with t |
| badright | Replace l with r |
| uses | Positive fields case with the unused binder y removed |
| dup | Repeated first projection with y removed |
| mixed | First field of x and second of y, requiring the second of x |
| scope | Both fields of x, requiring the second of y |
| noeta | Rebuild a record with eta disabled |

All four modes matched Agda on four positives and six negatives.
Agda reported unequal terms for the face mismatches, disallowed
dependencies for dup, mixed and scope, and unsolved constraints
for noeta. The checker left an unsolved implicit for each rejection.
With `--max-steps 100`, pair reported resource exhaustion and exited
with status 3. Agda double-checked
[unify.agda](../../../../agda-oxide/semantics/core/unify/unify.agda), and
all four modes checked its 1,071 definitions.

## Equal-output measurements

Use the first 120 lines of the upstream file in `quoq_prefix.agda`,
renaming the module to `quoq_prefix` and preserving the library flags.
Both builds checked 54 definitions. The prefix leaves a fixity
declaration for multiplication without its definition, so both builds
warned at 96:10. For repeated inference use the bare case in module
`stress`, replacing the final signature and clause with 512 copies
named test0 to test511. Agda double-checked the resulting file.
Both builds checked 522 definitions.

Use the reference command above with the absolute path to each input.
Discard one warmup pair, alternate fresh process order and compare
stdout byte for byte in every pair. The table reports four-pair medians.

| Input | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Prefix before | 8.880 | 8.650 | 742,629,376 | 80,926,247,866 |
| Prefix after | 8.330 | 8.155 | 741,679,104 | 80,926,886,390 |
| Bare before | 0.020 | 0.010 | 19,832,832 | 221,129,746.5 |
| Bare after | 0.020 | 0.010 | 19,898,368 | 221,340,862 |

Bare inference used 0.10% more instructions and 0.33% more peak
memory. The prefix used 0.0008% more instructions and 0.13% less
peak memory. Concurrent load varied, so no speedup is inferred
from the elapsed times.
