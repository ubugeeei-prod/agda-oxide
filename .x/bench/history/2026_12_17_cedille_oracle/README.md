# Cedille under Agda 2.8.0

Run each of the 50 [pinned Cedille sources](../2026_12_17_cedille_ial/README.md)
separately on exports of the tracked Agda files. With the two source
directories in the same relative positions, the command for each path is

```sh
agda --double-check --no-libraries -i cedille/src -i ial "cedille/$path"
```

The [results](results.txt) pair each path with success or the location
and code of its first error, including errors in imports. Agda accepts
24 files. Of the other 26, 14 fail at the declaration of `unfolding` in
`conversion.agda`, six have missing imports, two have names out of scope
and four have other parse errors.

Keep all 50 paths in the coverage denominator. The [22 paths checked
by Ag2O](../2026_12_17_cedille_rename/README.md) at 96389f2eb are a
subset of these 24. Both remaining paths depend on type inference for
the applied fold in `subst.agda`.
