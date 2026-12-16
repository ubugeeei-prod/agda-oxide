# Repeated endpoint joins in Rezk completion

[Decision 2171](../../../decisions/2171_repeated_endpoint_joins.md)
compares A `7287a7bb003d29eb2c40e763c8324588cf32f781` with
B `d06495ca63683c4d35a522570162d1398de00405`. Build
`agda-oxide/bin/agx.exe` with Dune and pinned OxCaml 5.4.0+ox.
Use Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` as `ROOT`.
Each run loads imports in a fresh process at default limits on a shared
Apple M2 Max, macOS 26.6.2.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/$FILE"
```

## Same result on an existing universe transport

All four reference runs of `Cubical/Data/Bool/Properties.agda`
returned byte-identical output with 133 checked definitions.

| Version | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.43 | 0.42 | 71254016 | 3589129307 |
| B | 0.43 | 0.41 | 71286784 | 3580243056 |
| B | 0.42 | 0.41 | 71434240 | 3577348322 |
| A | 0.43 | 0.41 | 71335936 | 3578995160 |

Mean instructions fell 0.15% and RSS rose 0.09%. Timing is too short
to infer a speedup.

## Original module and the prefix through RezkId

For `Cubical/Categories/RezkCompletion/Construction.agda` in reference
mode, the checks stop at different stages. B costs more and neither run
qualifies for package coverage.

| Version | Outcome | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| A | Mismatch at 296:10 | 16.02 | 15.20 | 936525824 | 151448923556 |
| B | Resource exhaustion | 40.57 | 39.66 | 1153941504 | 400562613743 |

In a scratch copy, save lines 1–301 of the module in `rezk_id.agda`
at the library root and change the module name to `rezk_id`.
SHA-256 is
`0829edeac8ec6079973b377d57b9dca37b91c35bd9e21936a3bb918a8d60bf85`.
Agda 2.8.0 with `--no-default-libraries` accepted the prefix.

| B mode | Outcome | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| reference | 63 definitions | 17.06 | 16.36 | 979238912 | 164133173306 |
| cached | 63 definitions | 16.90 | 16.63 | 980385792 | 164148823688 |
| projection | 63 definitions | 16.73 | 16.52 | 1044447232 | 165114338900 |
| native | 63 definitions | 16.71 | 16.48 | 981745664 | 164136702727 |

## Boundary checks

The three-edge and path composition examples in
`elab_glue_and_square_test.ml` each have a negative case substituting
a different middle path. Agda 2.8.0 and all four B modes accept the
positive witnesses and reject both substitutions at the boundary.
A rejects the repeated extent. With only the extent change, the
path composition witness still fails. The native tests cover reversed
order, missing endpoints, a different coordinate, a meet, a shared
join tree at the recognition limit and a larger shared tree.
