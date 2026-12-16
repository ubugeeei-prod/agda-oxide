# Global instance carrier discrimination

Use the Cubical Mini revision and pinned build from
[the relation trials](../2026_12_16_generalized_relation_arguments/README.md).
Compare that build (A) with 03d2a981 (B). Both use typed candidate
comparison. Run on the shared Apple M2 Max with the original package
flags and `ROOT` set to the package's `src` directory. Each command
runs in a fresh process with imports and default step limits.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Foundations/$f"
```

Run `HLevel/Base.agda` in reference mode in A, B, B, A order.
All outputs were byte-identical with 60 definitions.

| Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| A | 0.21, 0.20 | 35471360, 35471360 | 2004949304, 2003412661 |
| B | 0.20, 0.19 | 35340288, 35340288 | 1922660871, 1921640276 |

Mean instructions fell by 4.1% and peak RSS fell by 131072 bytes.
The cost remains about 3.4% above the earlier build without typed
comparison. A trial inspecting only bare variables on the query side
took 2013796710 and 2013245178 instructions. The retained filter also
recognizes the head of a projected or applied variable in the query.

On `Equiv/Base.agda`, B checked 56 definitions. Output remained
byte-identical to A across all modes.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 0.87 | 0.21 | 36864000 | 2078268817 |
| Cached | 0.21 | 0.20 | 36831232 | 2052585512 |
| Native | 0.21 | 0.20 | 36798464 | 2053916098 |
| Projection | 0.22 | 0.20 | 36749312 | 2064822370 |

Agda 2.8.0 `--no-default-libraries --double-check` in a scratch copy
of the package agreed with all four modes on six valid and nine invalid
carrier controls. These included both sort and arrow directions, local
and explicit evidence, applied and projected locals, hidden arguments,
a flexible candidate and a dependent carrier domain. Both mismatched
global instances failed with `InstanceNoCandidate`. Another six valid
and eight invalid isolated relation controls agreed with Agda
`--no-libraries --double-check`.

The lint target, 114 instance tests, 41 generalization tests,
136 elaboration tests and two differential suites passed.
Agda double-checked `instances_trials.agda` and Ag2O checked
199 definitions in reference mode. The added specification assumes
two known keys and separates selection from irrelevant conversion.
It does not prove the key extraction algorithm.
