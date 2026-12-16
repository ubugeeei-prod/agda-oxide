# Inspect retained applications before comparing their images

[Decision 2230](../../../decisions/2230_retained_arguments.md) keeps
the baseline. Compare `bf7fba445f2d4d290f491da7fbc5ba37cfbd9e0f`
(`bf7base`) with that revision plus [inspect.patch](inspect.patch)
(`inspect`). Apply with `git apply --unidiff-zero`. Build each with
`dune build --profile release agda-oxide/bin/ag2o.exe` using OxCaml
5.4.0+ox. The shared Apple M5 Pro ran competing builds throughout.
[Raw runs](runs.tsv) follow ABBA order, one fresh process per row.

Use Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` as the working
directory. Copy its library descriptor to a separate prefix directory.
Make `gp158.agda` there from lines 1–158 of
`Cubical/Algebra/Group/GroupPath.agda` with the module renamed to
`gp158`. SHA-256 is
`c03b19399f141873533a0ab711fb3c0151a4149d23e6fcbcd209bc8b99daca05`.
Agda 2.8.0 accepted the prefix from a scratch copy of the library
with `--no-default-libraries`. The full root is the original GroupPath.
The two controls are under `Cubical/Data/IterativeSets/`.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --include . --include "$PREFIX" "$FILE"
```

## Completed runs

All four outputs matched byte for byte per file. Changes below compare
arithmetic means. Wall clock includes contention.

| Root | Definitions | Instructions | Peak RSS | User time | Wall time |
| --- | ---: | ---: | ---: | ---: | ---: |
| gp158 | 114 | −2.95% | +16.23% | −2.65% | −1.67% |
| Sigma | 22 | +17.16% | −2.79% | +8.47% | +10.13% |
| OrderedPair | 10 | +10.99% | −4.61% | +9.13% | +0.13% |

All four complete GroupPath checks returned status 3 at the default
step limit. The amount checked before that limit may differ.

## Shared budget

As a separate diagnostic, give the same command the paths in
[batch.txt](batch.txt) in order, omitting the prefix include. With one
job the serial invocation shares its budget. Both processes exhausted it.
The baseline finished nine inputs and stopped on Singleton/Base.
The experiment finished eight and stopped on Sigma. Both builds passed
Sigma on its own. The batch is not a module coverage measurement.
