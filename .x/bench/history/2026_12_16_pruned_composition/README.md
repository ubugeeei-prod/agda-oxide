# Composition in lifting algebra proofs

The original `source/Lifting/Algebras.lagda` in TypeTopology at
`db9692d2733ffa5dca6256b6ad35e61cc53ccce3` has SHA-256
`d94c4cde46df309c7beb31b89881273ac79bfc694482404a867a28e1864e29c1`.
Agda 2.8.0 accepted the module in a scratch copy of the package.

```sh
agda --no-default-libraries source/Lifting/Algebras.lagda
```

Build `agda-oxide/bin/agx.exe` using Dune and pinned OxCaml 5.4.0+ox
on the shared Apple M2 Max. Use the original package options and the
source directory as `ROOT`. Each command includes imports and starts a
fresh process with default limits.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Lifting/Algebras.lagda"
```

Before the change, line 1015 left an implicit endpoint unsolved.
The isolated change integrated as 8ab69536 checked 264 definitions
with byte-identical output across modes.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 1.38 | 0.72 | 95469568 | 6315354314 |
| Cached | 0.73 | 0.71 | 95059968 | 6286826980 |
| Native | 0.75 | 0.73 | 94978048 | 6287189339 |
| Projection | 0.75 | 0.73 | 94633984 | 6322169064 |

For equal work, make a scratch copy named `Lifting/TExplicit.lagda`,
rename the module and change only `h ∘ φ` on line 495 to
`λ x → h (φ x)`. Run in reference mode on the sources of ec1fa11d
before and after the patch in A, B, B, A order. Each run produced
identical output with 264 definitions.

| Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| A | 0.74, 0.72 | 94781440, 94830592 | 6293864791, 6284211184 |
| B | 0.73, 0.75 | 95191040, 95567872 | 6286946731, 6289649702 |

B's peak RSS rose by up to 737280 bytes relative to A's maximum.
Mean instructions differed by less than 0.1%. These runs do not
establish a speedup.

Two valid compositions and four invalid ones matched Agda 2.8.0
with `--no-libraries --double-check` and all four modes. Exchanging
the maps or capturing a forbidden variable in either map still fails.
The lint target passed, along with 29 renaming, 255 unification, 110
metavariable and 135 elaboration cases and two differentials.

Of nine direct dependents, three checked in reference mode and in
Agda 2.8.0. They are `TwoAlgebrasOnOmega` (93 definitions),
`PowersOfOmegaAreFreeAlgebras` (204) and
`ProductsOfFreeAlgebrasAreFree` (207) under `Lifting`. Four roots
hit resource limits and two stopped on a lambda awaiting a projection.
