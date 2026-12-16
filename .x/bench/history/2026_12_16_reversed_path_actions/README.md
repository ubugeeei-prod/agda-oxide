# A blocked action on a reversed path

Cubical Mini at `fba95bc9622375fa5920851f13e7492f1adaf36e`
supplied `src/Foundations/Transport.agda`, SHA-256
`7bea4a92ce782790898a4df20bc5b5b08283dede7ee37ea97243fa1f55510423`.
Agda 2.8.0 accepted the module in a scratch copy of the package.

```sh
agda --no-default-libraries src/Foundations/Transport.agda +RTS -M4000M -RTS
```

Build `agda-oxide/bin/agx.exe` with Dune and pinned OxCaml 5.4.0+ox
on the shared Apple M2 Max. Each command starts a fresh process
and checks imports using the original package flags. Set `ROOT` to
the package's `src` directory.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/$f"
```

On 4de51014, the outer application in `subst-slice` stopped at
76:5 with a blocked `MPi`. Replacing only the inner operator with
direct application still failed. Writing the interval reversal
explicitly or replacing the outer operator with direct application
worked. Agda accepted all these controls.

With the isolated retry, the original `Foundations/Transport.agda`
checked 16 definitions with byte-identical output across all modes.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 0.94 | 0.22 | 37683200 | 2142597497 |
| Cached | 0.22 | 0.21 | 37634048 | 2120436648 |
| Native | 0.22 | 0.21 | 37666816 | 2120188901 |
| Projection | 0.22 | 0.21 | 37683200 | 2125845285 |

For equal work, use a scratch copy named `TLeft.agda` with module
`TLeft`. Replace line 76 with
`      (F {p i} $ transport-filler-ext (ap B p) i b)`.
SHA-256 was `488f595d242ae81c21e712040e59b207d4b4db73d7c6d0001edc272b8799e76b`.
Run in reference mode before (A) and after (B) the isolated change
in A, B, B, A order. All outputs were identical with 16 definitions.

| Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| A | 0.23, 0.23 | 37584896, 37601280 | 2120964695, 2112529860 |
| B | 0.23, 0.23 | 37683200, 37634048 | 2112907462, 2112440346 |

Peak RSS rose by 81920 bytes. Mean instructions differed by less
than 0.2%. No speedup is established. Two valid and three invalid
reduced examples matched Agda 2.8.0 `--no-libraries --double-check`
across the four modes. The invalid examples checked the wrong domain,
a missing function action and ambiguous witnesses.

The lint target, 122 expression tests, 114 instance tests,
136 elaboration tests and the interval differential passed.
Agda double-checked the accompanying proof and Ag2O checked
42 definitions in reference mode.
