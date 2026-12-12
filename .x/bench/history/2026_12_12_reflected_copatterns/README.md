# Reflected copattern checks

Compare the development build at `8488c2ac` with the
[reflected lambda change](../../../decisions/0866_reflected_copatterns.md)
on Darwin arm64. Use a separate checkout of Cubical at
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Check the module defining
the macro on both builds. Each pair reported the same 10 definitions.
Discard a warm-up pair and alternate build order for nine measured pairs.

```sh
/usr/bin/time -lp agx check --include "$dir" "$dir/Cubical/Reflection/StrictEquiv.agda"
```

| [Medians](samples.csv) | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.08 | 0.07 | 28,147,712 | 710,693,433 |
| After | 0.08 | 0.07 | 28,147,712 | 709,777,270 |

The control defines the macro. A separate check of its application in
Cubical.Functions.Embedding took 0.29 seconds with peak RSS of 57,671,680
bytes and 2,519,468,030 instructions. Only the new checker completed all
171 definitions, so timings of that module are not comparable.
