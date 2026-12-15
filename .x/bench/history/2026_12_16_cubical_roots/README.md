# Cubical square and cube roots

The [previous 819](../2026_12_15_recursive_path_images/checked.txt)
and [one new root](additions.txt) bring the [cumulative list](checked.txt)
to **820/1,257** (65.23%). The evaluator change landed as `246f29c8`.

[Decision 2103](../../../decisions/2103_wide_natural_operands.md) describes
the bounded evaluation change. Compare A `159f9049869f87f5e5c03fe2e761a7e163ccb6f1`
and B `0e93c594f19fa0b38316c254b56551a6df0d5099` on Apple M2 Max,
macOS 26.6.2 arm64, OxCaml 5.4.0+ox. Build `agda-oxide/bin/agx.exe`
with Dune. The measured executable SHA-256 values were
`53585ceca4d5249d4a99775d6b4f180b165e988d800be1618ec59d4bfb7544b2`
and `ae10a21d0bbe9e77d0bb93287952592054ca0d3fa2ceb53840f83614cebb2c6e`.

Use Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` as `ROOT`.
The SHA-256 of `Cubical/Data/Nat/Root.agda` is
`ff59d839222b3783158726dc0fa84ca1142287434d7991693e17b2a3ef4a4ccc`.
Use a fresh process for every measurement. Include startup and imports.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Cubical/Data/Nat/Root.agda"
```

## Complete module at default limits

| Build and mode | Result | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| A reference | Resource exhausted | 3.44 | 2.28 | 227835904 | 22819006334 |
| B reference | 87 definitions | 4.56 | 2.94 | 212860928 | 23038364815 |
| B cached | 87 definitions | 3.16 | 2.84 | 213188608 | 22988535185 |
| B native | 87 definitions | 3.52 | 2.99 | 211255296 | 23033713943 |
| B projection | 87 definitions | 3.23 | 2.92 | 213417984 | 23279883592 |

A exited 3 before completing the check, so its running time gives no
speedup comparison. All B runs exited 0 with identical output. Agda
2.8.0 accepted the original module with `agda --no-default-libraries
Cubical/Data/Nat/Root.agda` from a separate copy of the source root.

In another copy change the final expected digits on line 142 from
`25992104989487316476` to `25992104989487316477`. Agda rejected
`refl` at 143.7–11. All four B modes exited 1 with a typing diagnostic
at 143:7 showing the correct digits against the modified expectation.

## Equal-output control

Keep only lines 1–135 of the same file in a scratch copy. This preserves
the imports, search definitions and small root examples, and removes
the two twenty-digit assertions. Run the command above in reference mode
in ABBA order. All four runs exited 0 with identical output reporting
85 definitions.

| Run | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 3.20 | 2.86 | 212942848 | 22816723958 |
| B | 3.08 | 2.81 | 212992000 | 22804268305 |
| B | 3.07 | 2.79 | 213336064 | 22816723078 |
| A | 3.13 | 2.85 | 212992000 | 22779885624 |

Mean instructions increased by 0.053% and mean peak RSS by 0.092%.
Wall and user time decreased by 2.84% and 1.93% respectively in this
short sample on a shared machine. The clear gain is completing the full
module within the original resource limits.
