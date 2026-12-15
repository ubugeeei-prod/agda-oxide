# Universes of solved type arguments

Compare `9becdee2` with the [early level comparison](../../../decisions/2126_solution_universes.md)
on macOS arm64, Apple M2 Max, OxCaml 5.4.0+ox. Build the default
`agda-oxide/bin/ag2o.exe` target with four Dune jobs.

## Original package sources

Use [agda-unimath at 6ccc9c784201](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817).
From the fixture root, Agda 2.8.0 accepted each original file in a
separate checkout with the package's own library settings. With
`SRC` set to the source directory, run each Ag2O check in a fresh
process with default budgets.

```
agda --no-default-libraries src/FILE +RTS -M4300M -RTS
ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include SRC SRC/FILE
```

The baseline failed at line 80, column 9 of the first root on an
unsolved implicit argument. The other roots import it. Each row
lists reference, cached, native and projection measurements from
`/usr/bin/time -lp`. Output matched byte for byte across each row.

| File | Definitions | Wall seconds | User seconds | Peak resident bytes |
| --- | ---: | --- | --- | --- |
| `foundation/truncation-images-of-maps.lagda.md` | 9 | 4.21 4.15 4.15 4.24 | 4.12 4.07 4.07 4.15 | 549421056 549470208 549453824 549060608 |
| `foundation/0-images-of-maps.lagda.md` | 4 | 4.12 4.05 4.05 4.08 | 4.03 3.95 3.96 3.99 | 549847040 549797888 549322752 549617664 |
| `group-theory/quotient-groups-concrete-groups.lagda.md` | 26 | 6.89 25.08 31.61 15.09 | 6.72 8.93 8.62 8.96 | 622821376 623443968 623919104 622968832 |

The machine ran concurrent builds during the quotient checks. Their
wall times are unsuitable for ranking the evaluators.

The native metas, heads, head elimination, head application and
indices executables passed 274 named cases including differentials.
All four modes agreed with Agda 2.8.0
`--double-check --ignore-interfaces --no-libraries` on 16 small
sources. Four passed, including named and constructed pairs.
Twelve failed, including a wrong universe, a result independent
of the argument, and reciprocal proof constraints alone.

## Equal-output comparisons

Repeat the same check command in reference mode on two successful
inputs. Each row gives fresh processes in baseline, candidate,
candidate, baseline order. Standard output was byte-identical.

| Input under `foundation/` | Wall seconds | User seconds | Peak resident bytes | Retired instructions |
| --- | --- | --- | --- | --- |
| `equality-fibers-of-maps.lagda.md` | 0.28 0.28 0.30 0.28 | 0.27 0.27 0.28 0.27 | 56311808 56082432 56246272 56279040 | 2596609820 2598932665 2604245728 2592899972 |
| `diagonals-of-maps.lagda.md` | 0.78 0.77 0.76 0.77 | 0.75 0.74 0.74 0.74 | 116129792 116899840 116031488 116064256 | 7129542083 7152814331 7165611389 7135930987 |

The earlier candidate checked for solved types after every conversion
that assigned a metavariable. It increased mean retired instructions
by 3.94% and 4.39% on these inputs. Looking for joined levels before
a common-head comparison reduced these increases to 0.26% and 0.37%.
The measurements show the cost of additional inference.
