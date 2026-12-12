# Checking a sequence of dependent record fields

Compare `ff0fa3d9` with [decision 0896](../../../decisions/0896_copattern_laws.md)
on macOS arm64 with OxCaml 5.4.0+ox. Use the `Law` source test in
`copatterns_test.ml` with `app x z ≡ fst x` and no second law.
Give the operation body explicitly as `fst x` and repeat the test
declaration with 48 distinct names. Agda 2.8.0 accepts this input
with double checking.

Each fresh process runs `agx check --safe --jobs 1` on ten copies of
the same path. Both binaries report 152 definitions per input.
Medians use nine alternating pairs after one warmup pair with
`/usr/bin/time -lp`.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.05 | 0.03 | 21086208 | 460482777 |
| Ordered fields | 0.04 | 0.03 | 21086208 | 460311628 |

The wall time difference is one timer increment. User time and RSS
are unchanged. This compares the shared field checks. Leaving the
operation implicit changes the outcome and is tested separately.
