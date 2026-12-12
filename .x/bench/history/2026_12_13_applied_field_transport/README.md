# Checking applied field transport

Compare `d895efd9` with [decision 0904](../../../decisions/0904_applied_field_transport.md)
on macOS arm64 with OxCaml 5.4.0+ox. Take the safe Cubical `R`
example in `elab_test.ml` with `value : B x`. Use the same left
side of the `move` equality on both sides and repeat this declaration
under 50 distinct names. Agda 2.8.0 accepts it with double checking.
Both checker binaries report 54 definitions per input.

Each fresh process runs `agx check --safe --jobs 1` on ten copies of
the input path. Medians use nine alternating pairs after one warmup
pair measured with `/usr/bin/time -lp`.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.07 | 0.06 | 23183360 | 778330147 |
| Applied fields | 0.07 | 0.06 | 20758528 | 756692142 |

Wall and user times are unchanged at this resolution. On the
separate Slice.Base workload, the reduction alone exhausted even
350 million steps and passed with 500 million. With reuse inside
the rigid bound calculation, the same 126 definitions pass within
the default 100 million steps.
