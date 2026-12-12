# Forward signature inference control

Compare the development build at `0f4954c2` with the same checkout plus
[decision 0835](../../../decisions/0835_mutual_signature_scope.md) on
Darwin arm64 with OxCaml 5.4.0+ox. Copy the standard library v2.4 source
`src/Data/List/Fresh/Relation/Unary/All.agda` under the same module
path and make the relation argument explicit in the signature at line 47.

```agda
append : ∀ xs ys → All {R = R} (_#[ R ] ys) xs → List# A R
```

This isolates the cost on a shared successful workload. Only the changed
build accepts the original declaration. Run each fresh process with
`agx check --jobs 1 --safe --include STANDARD_LIBRARY/src FILE`.
Both builds printed the same 13-definition summary on every run.
Discard one warm-up pair, alternate order and record nine pairs using
`/usr/bin/time -lp`. [Raw samples](control.csv) give these medians.

| Measure | Before | After |
|---|---:|---:|
| Wall seconds | 0.17 | 0.17 |
| User CPU seconds | 0.15 | 0.15 |
| Peak RSS bytes | 42,500,096 | 42,549,248 |
| Retired instructions | 1,391,528,542 | 1,389,814,869 |

The small RSS increase is within the spread of the baseline samples.
The wall times are indistinguishable at this timer's resolution.
