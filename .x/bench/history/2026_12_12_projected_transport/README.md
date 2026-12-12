# Projected transport

Compare the Darwin arm64 development build at `1e578e3e` with the
[projection change](../../../decisions/0869_projected_transport.md).
Use the unmodified Cubical tree at `f92da774dd687f717fd0db4e095768e1b73c7a8f`.
Each fresh process checked 171 definitions with identical output.
Discard one warm-up pair and alternate order for nine measured pairs.

```sh
/usr/bin/time -lp agx check --include "$dir" "$dir/Cubical/Functions/Embedding.agda"
```

| [Medians](samples.csv) | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.29 | 0.28 | 57,868,288 | 2,512,080,230 |
| After | 0.29 | 0.27 | 57,868,288 | 2,512,074,398 |

Checking Cubical.Data.Sum.Properties and Cubical.Foundations.Pointed.Homogeneous
together in a separate process took 0.32 seconds and 115,048,448 bytes
peak RSS with the new evaluator. They previously failed, so there is no
equivalent timing comparison for those two inputs.
