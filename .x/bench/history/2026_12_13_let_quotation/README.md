# Quoting a where definition across let bindings

Compare `8afeb129` and [decision 0943](../../../decisions/0943_let_quotation.md)
on macOS arm64 with OxCaml 5.4.0+ox. Import Agda.Builtin.Nat and
`Name` from Agda.Builtin.Reflection in a safe module without K.
Declare a record `Pair` with constructor `_,_` and fields `fst snd : Nat`.
Use suffixes 0 to 31 for the following definition.

```agda
test0 : Pair → Name
test0 p =
  let x , y = p
      f : Pair → Nat
      f (m , n) = x + n
      z = f p
  in quote helper
  where
  helper = 1
```

Agda 2.8.0 accepts the source with double checking. Both builds check
228 definitions per copy with sixteen copies of the path passed to each
fresh `agx check --safe --jobs 1` process. The medians use nine alternating
pairs after one warmup pair with `/usr/bin/time -lp`.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.11 | 0.09 | 22216704 | 958313306 |
| Register each binding | 0.11 | 0.09 | 21807104 | 957711043 |

The wall and user times were unchanged. Median peak RSS fell by 400 KiB.
The source tests cover rejected quotations, whose results change.
