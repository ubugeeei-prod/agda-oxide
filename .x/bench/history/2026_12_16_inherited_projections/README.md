# Inherited with-clause projections

Agda 2.8.0 `--no-libraries --double-check` and reference, cached, native
and projection evaluation agreed on seven `-Werror` controls. Three
accepted an ellipsis under a dotted projection, including a record
member and a parent with two scrutinees. Both projection direction
changes and a mismatch after a separate inherited group failed. Agda
promoted the warning while Ag2O refused to decide it. All rejected
the inherited clause returning `Set₁` where `Set` was required.

The 73 copattern cases, with-clause differential, 25 declaration
warning cases, 9 trigger cases and `@lint` passed. Kitcat's
`Core/Trait/Eq.lagda.md` advanced from the projection warning to a
type error in its import `Core/Kan.lagda.md` at line 134 on this
branch. No package count depends on the controls.

## Equal output

Use OxCaml 5.4.0+ox on the shared Apple M2 Max. A is the Dune
`agda-oxide/bin/agx.exe` at 9cf0f3b3 and B adds the inherited
projection change. Build a file named `WithReps.agda` with the
following contents and repeat the definition for indices 1 through
127, changing only its name.

```agda
{-# OPTIONS -Werror #-}
data B : Set where
  yes no : B

f0 : B → B
f0 x with x | x
... | yes | _ = yes
... | no | _ = no
```

Agda accepted the file. Run a fresh process for each row.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode reference --include "$ROOT" "$ROOT/WithReps.agda"
```

| Build | Seconds | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| A | 0.01 | 16695296 | 97202311 |
| B | 0.01 | 16678912 | 96841681 |
| B | 0.01 | 16678912 | 96670218 |
| A | 0.01 | 16678912 | 96502226 |

All four outputs matched byte for byte with 259 checked definitions.
Average instruction counts were within 0.1%. The timings have
insufficient resolution to distinguish the two builds.
