# Reflection signatures in agda-unimath

[Decision 1449](../../../decisions/1449_reflection_roles.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,331](../2026_12_15_local_families/current.txt)
plus 6 newly verified paths bring the total to **3,337 of 9,424** (35.41%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,284 for v0.9, 3,287 for 2d159b4d and 3,335 for f92da774.

agda-unimath reaches **1,920 of 3,071**. The first five files passed
with the change in dfe9f1f7. The recursive term signatures in 9a380922
add the sixth file. All four modes gave identical output with no
diagnostics within each batch. Use the pinned agda-unimath at 6ccc9c78.

| Batch | reflection module | Definitions |
| --- | --- | ---: |
| 1 | arguments | 16 |
| 1 | metavariables | 10 |
| 1 | abstractions | 2 |
| 1 | fixity | 12 |
| 1 | literals | 8 |
| 2 | terms | 30 |

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include .x/fixtures/git/agda_unimath/src "$@"
```

Agda 2.8.0 accepted each module in a clean export of src and
agda-unimath.agda-lib with `agda --no-default-libraries --double-check "$FILE"`.
Keep the library flags including --no-import-sorts. The three malformed
sort bindings (wrong constructor arity, missing term type, wrong field)
failed in Agda and every Ag2O mode. Native checks passed 89 pragma cases
and the primitive differential suite.

## Same-output controls

Each row shows four runs in baseline, change, change, baseline order on
the pinned compiler, reference mode, /usr/bin/time -lp. Names compares
c7cb10fa with the first reflection change alone. Literals compares
dfe9f1f7 with the combined changes through 9a380922, including unrelated
core work. Both controls had identical output. Under concurrent load
the first mean user time rose 24%, the second fell 17%. Neither result
establishes a speedup.

| Module | User s | Peak RSS bytes | Instructions |
| --- | --- | --- | --- |
| names | 0.32 0.33 0.45 0.31 | 56213504 55640064 55738368 55623680 | 2332900820 2319752888 2317423583 2321780893 |
| literals | 0.36 0.29 0.34 0.40 | 56754176 56328192 55918592 56393728 | 2345827366 2342033806 2343691492 2341114408 |
