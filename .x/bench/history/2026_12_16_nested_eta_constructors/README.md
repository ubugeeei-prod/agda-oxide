# Nested eta record constructors

Compare `87763129` and the [nested eta constructor change](../../../decisions/2112_nested_eta_constructors.md)
on macOS arm64, Apple M2 Max, OxCaml 5.4.0+ox. Build
`agda-oxide/bin/ag2o.exe` with four Dune jobs.

## Package coverage

Use [agda-unimath at 6ccc9c784201](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817).
Agda 2.8.0 accepted `agda --no-default-libraries src/foundation/diagonals-of-maps.lagda.md`
in a separate copy of the same fixture. With `SRC` set to the package
source directory, run each mode in a fresh process with default limits.

```
ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include SRC SRC/foundation/diagonals-of-maps.lagda.md
```

The baseline stopped at line 58, column 39 on `pr2 (pr2 t) ≟ refl`.
All four candidate modes checked **10 definitions** with identical output.

| Mode | Wall seconds | User seconds | Peak resident bytes |
| --- | ---: | ---: | ---: |
| reference | 1.46 | 0.76 | 116047872 |
| cached | 0.79 | 0.75 | 116031488 |
| native | 0.76 | 0.74 | 116244480 |
| projection | 0.77 | 0.74 | 116146176 |

The native indices suite passed 81 cases. All four modes agreed with
Agda 2.8.0 `--double-check --ignore-interfaces --no-libraries` on
four accepted and nine rejected examples. These include both directions
of a nested projection equation, a wrong conclusion, disabling eta on
either record and repeating a match under `--without-K`.

## Equal-output checks

Run the command above in reference mode with each of the following
inputs under `/usr/bin/time -lp`. Use fresh processes in baseline,
candidate, candidate, baseline order. Compare standard output byte for
byte. All processes succeeded.

- Fibers uses the unchanged import
  `foundation/equality-fibers-of-maps.lagda.md` with 14 definitions.
- Siblings uses the `Fiber` and `Pullback` definitions in
  [the regression test](../../../../agda-oxide/semantics/elab/constraints/index_unification_test.ml).
  In its parameterised module replace the reconstruction and its law
  with 100 differently named copies of
  `test : (p : first t ≡ other (rest t)) → first t ≡ other (rest t)`
  and `test refl = refl`. This checks 109 definitions through the
  existing nested refinement branch.

| Input | Wall seconds | Peak resident bytes | Retired instructions |
| --- | --- | --- | --- |
| Fibers | 0.29 0.28 0.29 0.28 | 56541184 56541184 56573952 56623104 | 2595854218 2587668911 2588400411 2587748392 |
| Siblings | 0.01 0.01 0.01 0.01 | 20709376 20774912 20742144 20725760 | 99550261 99308234 99052622 99092488 |

Mean instruction counts changed by −0.15% and −0.14%, respectively.
Mean peak resident memory on the sibling workload increased by 40 KiB.
The two short comparisons do not establish a speedup.
