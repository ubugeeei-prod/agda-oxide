# Constant path families in Rezk completion

[Decision 2168](../../../decisions/2168_constant_path_families.md)
compares A `4d08f53abd426a016b85784caae9c3b2159e46d8` and B
`78ea11844990ed97e5a7db06c6d0a44dde4e4c27`. Build
`agda-oxide/bin/agx.exe` with Dune and pinned OxCaml 5.4.0+ox.
These measurements used a shared Apple M2 Max running macOS 26.6.2.
Each fresh process loaded all imports with default limits.

Use a scratch copy of Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` as `ROOT`.
For `uvmini.agda`, keep lines 6, 8, 10–19, 23–24, 30, 34–35, 75–78,
80, 82–87 and 215–230 of
`Cubical/Categories/RezkCompletion/Construction.agda`. Name the module
`uvmini` and remove two spaces from lines beginning with four spaces
followed by `H-`. Its SHA-256 is
`f3ff110b542e647eeb2c7c58fb6341be5ec4354783e3bbad60fa40adc0f21e6f`.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/$FILE"
```

| Version and mode | Outcome | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| A reference | Depth exhausted | 9.53 | 7.22 | 412172288 | 58614946544 |
| B reference | 26 definitions | 6.93 | 6.14 | 404750336 | 58561846294 |
| B cached | 26 definitions | 6.23 | 6.02 | 402292736 | 58526563900 |
| B native | 26 definitions | 5.92 | 5.81 | 406487040 | 58644456087 |
| B projection | 26 definitions | 5.97 | 5.86 | 407896064 | 59434246654 |

## Equal-output control

Copy the reduction to `uvfixed.agda` and update the module name.
Replace the start of both definitions, keeping the original right
operand of `$`.

```agda
  H-inc-ua {x} {y} {z} f = TypeOfHLevel≡ 2 {X = H-inc x y} {Y = H-inc x z} $ isoToPath λ where
  H-ua-inc {x} {y} {z} f = TypeOfHLevel≡ 2 {X = H-inc x z} {Y = H-inc y z} $ isoToPath λ where
```

The SHA-256 is
`72fe59c9c5322e5b99f8c0d06e2de2893610a8fa7c136e97ab5d1014a930d726`.
All four reference runs returned the same 26-definition result.

| Version | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 5.85 | 5.78 | 405176320 | 58480391069 |
| B | 5.98 | 5.90 | 402178048 | 58471243412 |
| B | 5.99 | 5.91 | 403095552 | 58468880504 |
| A | 6.05 | 5.95 | 402210816 | 58471446900 |

Agda 2.8.0 accepted both reductions from the scratch root with
`agda --no-default-libraries`. The smaller native test also agreed
with Agda on both rejections at the inverse field.

The mean wall time increased 0.59% and user CPU time increased
0.68%. Peak RSS fell 0.26% and retired instructions fell 0.01%.

## Complete module

Under the same command in reference mode, A exhausted the default
budget after 75.09 s wall and 18.25 s user time, with 930185216
bytes peak RSS and 148925304185 retired instructions. B reached a
type mismatch at 296:10 in 15.27 s wall and 15.00 s user time, with
940474368 bytes peak RSS and 151939395046 retired instructions.
Different outcomes and varying host load preclude a speedup claim.
The original file stays outside the checked inventory.
