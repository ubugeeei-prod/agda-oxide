# Counting patterns before a projection

Compare `93dc93fe` and [decision 0928](../../../decisions/0928_hidden_projection_arguments.md)
on macOS arm64 with OxCaml 5.4.0+ox. Import Agda.Builtin.Nat and
Agda.Builtin.Equality in a safe module. Open a record `Box` with
one field `get : Nat`. Repeat the following group with suffixes 0 to 39.

```agda
f0 : {n : Nat} → Nat → Box
f0 {suc n} whole@(suc x) .get = n + whole
f0 {suc n} zero .get = n
f0 {zero} x .get = x
```

Agda 2.8.0 accepts this module with double checking. Both builds report
83 definitions for each of 30 copies of the input path in one
`agx check --safe --jobs 1` process. Medians use nine alternating pairs
after one warmup pair measured by `/usr/bin/time -lp`.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.09 | 0.06 | 21217280 | 851152495 |
| Shared argument form | 0.09 | 0.06 | 21315584 | 852247193 |

The two times were unchanged. Median peak RSS grew by 96 KiB and
retired instructions by 0.13%. Moving the as-pattern onto the hidden
argument changes the result, so the source tests cover that case.
