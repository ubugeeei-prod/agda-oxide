# Checking field helpers and ordinary named modules

Compare `d5d8b76b` with [decision 0924](../../../decisions/0924_named_field_modules.md)
on macOS arm64, OxCaml 5.4.0+ox. Import Agda.Builtin.Nat in a safe
module and declare a record Box with fields `run : Nat → Nat` and
`other : Nat`. Open Box and repeat this group for suffixes 0 to 31.

```agda
f0 : Nat → Nat
f0 n = value module Field0 where
  value : Nat
  value = suc n
box0 : Nat → Box
box0 n .run x = answer where
  answer : Nat
  answer = n + x
box0 n .other = Field0.value n
```

Agda 2.8.0 accepts the input with double checking. Both builds report
196 definitions for each of 15 copies of the path in one fresh
`agx check --safe --jobs 1` process. Medians use nine alternating pairs
after a warmup pair, measured by `/usr/bin/time -lp`.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.05 | 0.03 | 21495808 | 443932994 |
| Shared pending modules | 0.05 | 0.03 | 21577728 | 443913489 |

Wall and user times were unchanged. Median peak RSS increased by
80 KiB. This measures the existing common paths. Named field modules
change the outcome and are covered separately by the source tests.
