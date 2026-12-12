# Application heads during conversion

Compared e8189882 and the conversion change in decision 0875 on Darwin arm64
with the pinned OxCaml 5.4.0+ox development build. All numbers below are
medians. The host also ran other builds, so small elapsed differences warrant
caution.

## Fresh package checks

[Raw pairs](packages.csv) alternate order after one discarded warm-up pair
per module. Run `agx check --jobs 1 --include ROOT PATH` under
`/usr/bin/time -lp` with a fresh process per check. Elapsed milliseconds
include launch and collection. Both versions had to exit successfully and
print exactly `checked PATH (N definitions)` followed by a newline.
ROOT was Cubical b150186d or standard-library 2a5a0dec's src directory.

| Module | N | Pairs | Before ms | After ms | Time change | Peak RSS change | Instructions change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Cubical.Foundations.Cubes.Subtypes | 24 | 11 | 1032.031 | 1004.712 | −2.65% | −1.08% | −3.07% |
| Cubical.Foundations.Cubes.Dependent | 18 | 11 | 270.443 | 273.214 | +1.02% | +1.50% | +0.31% |
| Data.Nat.Properties | 2099 | 9 | 459.756 | 478.076 | +3.98% | −0.51% | +0.24% |
| Data.Rational.Solver | 59 | 3 | 8335.346 | 8446.704 | +1.34% | −5.00% | −0.41% |

Only Subtypes improved across all three measurements. The other elapsed
medians rose, especially Nat.Properties. The largest RSS saving was about
17.5 MB on Rational.Solver, with only three pairs.

## Scaling an ordinary application

[Raw batches](allocations.csv) compare the original Unify source compiled as
Before with the candidate linked into the same native process. For each
arity n, prebuild an axiom head with n Set arguments and the body
`head A ... A ?m` of a binary function `f A B`. Solve the last argument
to the axiom T. In each iteration run `instantiate_solved st 2 body` and
check structural equality with `head A ... A T`, then require
`nonvariant_arguments st f` to return 2. Check equal evaluation step charges
before timing. Both implementations receive the same immutable term.

Discard one warm-up pair and alternate seven measured pairs. Call
`Gc.full_major` before each batch. Report `Sys.time` per batch in ms and
the rounded `Gc.allocated_bytes` delta per iteration including assertions.

| Arguments | Iterations | Before ms | After ms | Before bytes | After bytes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 4096 | 1.920 | 1.219 | 4952 | 984 |
| 32 | 1024 | 2.460 | 0.772 | 33176 | 984 |
| 128 | 256 | 9.126 | 1.154 | 422552 | 984 |
| 512 | 64 | 31.906 | 1.163 | 6403737 | 985 |

The constant allocation observed here depends on the unchanged prefix.
A replacement near the head still requires rebuilding the enclosing calls.
