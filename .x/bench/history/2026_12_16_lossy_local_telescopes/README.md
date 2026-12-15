# Closing local signatures over graph equality

[Decision 2117](../../../decisions/2117_lossy_local_telescopes.md) changes the
default reader for variable domains. Compare A `4a7c9fe70203ac494daf587561b80c16c5bd17f6`
and B `9cd902053280c6c4529df100045f833397cfe843` on a shared Apple M2 Max
running macOS 26.6.2, using OxCaml 5.4.0+ox and Dune. Build
`agda-oxide/bin/agx.exe`. Use Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`
as `ROOT` with its original library flags. Each measurement includes all
imports in a fresh process.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/$FILE"
```

## Reproduce the expensive telescope

In a scratch copy of the library keep lines 1–36 of
`Cubical/Data/IterativeSets/W.agda`, then append these five lines.
This keeps the original graph definitions, the equality argument and
a local signature.

```agda
              → El⁰ z → El⁰ z
  graphV⁰-inj z z' h h' p b = witness
    where
      witness : El⁰ z
      witness = b
```

The resulting SHA-256 is
`afc49a453366b402dfc59224946bc258ba0d02118eb105c9079ea7ed7ac8c02e`.

| Version | Outcome | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| A reference | Resource exhausted | 9.93 | 8.98 | 254885888 | 102265803041 |
| B reference | 8 definitions | 2.04 | 1.32 | 151928832 | 11918287584 |
| B cached | 8 definitions | 1.41 | 1.36 | 151732224 | 11894225045 |
| B native | 8 definitions | 1.46 | 1.38 | 151961600 | 11906994265 |
| B projection | 8 definitions | 1.45 | 1.39 | 153387008 | 11977567639 |

A exhausted its budget before finishing. The different outcomes preclude
a speedup ratio. Agda 2.8.0 accepted the reduction from the scratch root
with `agda --no-default-libraries Cubical/Data/IterativeSets/W.agda`.
Changing the last line to `witness = h b` produces a type error at 41:17
in all four B checks and Agda.

## Equal output on a complete module

Use `Cubical/Data/IterativeSets/Sum.agda`, which also enables
`--lossy-unification`. All four reference runs exited 0 with identical
output reporting 14 definitions.

| Run | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 4.22 | 3.71 | 157040640 | 29893984458 |
| B | 4.50 | 3.65 | 157319168 | 29903805768 |
| B | 4.49 | 3.70 | 157220864 | 29904914942 |
| A | 5.53 | 3.79 | 157057024 | 29895797335 |

Mean instructions increased 0.032% and mean peak RSS increased 0.14%.
Mean user time fell 2.0%. Wall time varied substantially on this host.

## Unfinished full module

The original `W.agda` still returned 3 on both builds at the default
budget in reference mode. Peak RSS ranged from 254,541,824 to 255,148,032
bytes on A and was 216,891,392 bytes on B. The builds reach different
points. No result here increases package coverage.

An earlier diagnostic build on `87763129` sampled the stack at multiples
of 2²¹ steps. Of 48 samples, 45 included `Eval_limits.variable_bound.go`.
A separate trace found a private bound walk during `Context.close` for
`graphV⁰-inj` running for over eight million steps. A private
trial adding an 8,192-slot identity table after 16,384 steps reached
readback but was stopped at 5,766,807,552 bytes RSS. Wider readback
buckets and capture of independent transport fields also reached
multi-gigabyte peaks. None of these trials is in B.
