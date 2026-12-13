# Common descent of two naturals

On Apple Silicon compare 61f6bf28 with the
[simultaneous predecessor rule](../../../decisions/1125_common_descent.md).
Use the pinned compiler and run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact diagonal_suite.agda`
in reference mode, alternating build order for
[eight pairs](pairs.csv) including the cold pair. Both builds
returned byte-identical results for 11 definitions. Times below
the timer's resolution are shown as less than 0.01 seconds.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 61f6bf28 | 0.02 | 0.02 | 25,436,160 | 239,277,249 |
| Common descent | <0.01 | <0.01 | 10,125,312 | 56,020,552 |

All four modes also check the equality for 4,294,967,296 and
4,294,967,297 with result 1 and reject result 2. The larger
Cubical.Data.Fast.Int.Order run still exhausts its budget after
24.00 user seconds with 2,097,528,832 bytes peak RSS.

```agda
{-# OPTIONS --safe #-}
module diagonal_suite where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
diff : Nat → Nat → Nat
diff m zero = m
diff zero (suc n) = suc n
diff (suc m) (suc n) = diff m n

test : diff 8000 8001 ≡ 1
test = refl

a : diff 16000 16000 ≡ 0
a = refl
b : diff 16000 16001 ≡ 1
b = refl
c : diff 16000 16002 ≡ 2
c = refl
d : diff 16000 16003 ≡ 3
d = refl
e : diff 16000 16004 ≡ 4
e = refl
f : diff 16001 16000 ≡ 1
f = refl
g : diff 16002 16000 ≡ 2
g = refl
h : diff 16003 16000 ≡ 3
h = refl
i : diff 16004 16000 ≡ 4
i = refl
```
