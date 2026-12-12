# Partial applications in Cubical conversion

Compare `938314be` with [the revised comparison](../../../decisions/0865_partial_comparisons.md)
on Darwin arm64 with the pinned OxCaml 5.4.0+ox development build.
Use fresh `agx check --jobs 1 --include "$root" "$path"` processes
with the pinned Cubical root or standard library source directory.
Alternate order, discard one warm-up pair per workload and require
exit status zero with byte-identical output, including definition count.
Time includes starting `/usr/bin/time -lp` for peak resident bytes and
retired instructions. Concurrent builds can affect wall times.

Medians of the [raw pairs](times.csv) follow. The first three paths
are under `Cubical/Foundations/Cubes`.

| Module | Definitions | Pairs | Wall ms | Peak resident bytes | Retired instructions |
|---|---:|---:|---:|---:|---:|
| Subtypes | 24 | 5 | 14,336.726 → 2,379.225 | 99,762,176 → 80,789,504 | −83.69% |
| Dependent | 18 | 9 | 262.929 → 259.927 | 52,609,024 → 52,461,568 | −0.57% |
| Base | 33 | 9 | 86.488 → 85.116 | 27,787,264 → 27,672,576 | −1.52% |
| Data.Nat.Properties | 2,099 | 7 | 401.771 → 400.657 | 96,468,992 → 96,534,528 | −0.03% |

Subtypes time fell 83.40% and peak resident bytes fell 19.02%.
Peak resident bytes for Data.Nat.Properties rose 0.07%.

## Budget and error controls

Binary search the first successful `--max-steps` value for this source
with zero, four, eight, twelve or sixteen nested applications of `wrap`
around each occurrence of `f` in the arguments of `P`. Require four
definitions and a resource error one step below the minimum. At sixteen
applications the [minimum](steps.csv) fell from 131,691 to 773.

```agda
module Nested where
open import Agda.Builtin.Nat
wrap : (Nat → Nat) → Nat → Nat
wrap f x = f x
postulate
  P : (Nat → Nat) → Set
  given : (f : Nat → Nat) → P (f)
test : (f g : Nat → Nat) → P (f)
test f g = given f
```

Agda 2.8.0 with `--double-check` accepted the sixteen-layer source.
At five layers, changing the argument in the type of `test` to
wrap `g` instead of `f` failed in Agda and both builds. Both builds
gave matching diagnostics for this case and for
[an unresolved argument](../../../fixtures/owned/rejected/metas/partial_application_spine.agda),
which Agda also rejected.
