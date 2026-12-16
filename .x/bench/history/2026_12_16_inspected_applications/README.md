# Inspecting applications in Cubical group coherence

[Decision 2250](../../../decisions/2250_inspected_applications.md)
combines congruence inside the current inspection with a bounded
continuation of clause discovery. Compare `precon`, commit
`635ed1af02ba0d87084487e92ba392353b4a5e18`, and `block`, that source
with the two changes. Build with the pinned OxCaml 5.4.0+ox compiler
using `dune build --profile release agda-oxide/bin/ag2o.exe`.
The measurements use separate processes on a shared Apple M5 Pro.

Use Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` as the working
directory. Copy its library descriptor into a separate prefix directory.
For gp158 and gp206 take the first 158 and 206 lines respectively of
`Cubical/Algebra/Group/GroupPath.agda`, renaming the top-level module
to match the shorter filename. Agda 2.8.0 accepted both with
`--no-default-libraries` inside a scratch copy of the library.
The three other files are under `Cubical/Data/IterativeSets/`.

| Prefix | SHA-256 |
| --- | --- |
| gp158 | `c03b19399f141873533a0ab711fb3c0151a4149d23e6fcbcd209bc8b99daca05` |
| gp206 | `663ad13c4ccd67390707d2a36993759dff9420b14c85564062e03b53fa9a8275` |

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --include . --include "$PREFIX" "$FILE"
```

## Identical outputs

All four runs of each input printed the same bytes and returned zero.
Compare arithmetic means of the two samples per build in [execution
order](runs.tsv). Wall times include concurrent builds.

| Input | Definitions | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: | ---: |
| Sigma | 22 | −20.30% | −8.08% | −16.49% | −16.72% |
| Sum | 14 | −60.21% | −10.39% | −51.64% | −58.13% |
| OrderedPair | 10 | −17.90% | −7.49% | −17.62% | −26.16% |
| gp158 | 114 | −15.03% | −11.28% | −14.32% | −21.58% |

## Incomplete runs and a larger diagnostic budget

Use the original file without the prefix include for the full check.
For gp206 only, pass `--max-steps 180000000`. Both full checks exhausted
the default 100 million steps. Peak memory rose by 211,615,744 bytes.
The amount of work completed before exhaustion differs, so the rows
below do not estimate a speedup.

| File | Build | Result | Instructions | Peak RSS bytes | User s | Wall s |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| GroupPath | precon | Resource | 116348577482 | 454508544 | 13.73 | 23.00 |
| GroupPath | block | Resource | 118572395982 | 666124288 | 14.09 | 23.79 |
| gp206 | precon | Resource | 155672445465 | 646381568 | 19.00 | 23.99 |
| gp206 | block | 121 definitions | 171465594126 | 688668672 | 20.58 | 28.63 |

In the [tree regression](../../../../agda-oxide/semantics/elab/datatypes/termination_group_test.ml)
the baseline exhausted 3,000 steps in all four modes. The new version
accepted eight definitions in each mode. Agda 2.8.0 accepted the same
typed lambda tree. Both checkers rejected the nondecreasing call in
the last field. Charging every raw node in a preliminary version also
exhausted 3,000 steps. The final walk charges each started block of
128 nodes beyond the original window. Neither prefix adds a module
to the coverage inventory.
