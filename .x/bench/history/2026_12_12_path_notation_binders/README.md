# Checking notation binders

Compare `6812d41e` and [decision 0830](../../decisions/0830_path_notation_binders.md)
on macOS arm64 with the pinned OxCaml 5.4.0+ox development build.
Alternate build order across ten pairs of fresh `agx check --jobs 1`
processes in reference mode. Report the medians of `/usr/bin/time -lp`
after one warm-up pair.

| Input | Wall s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| 30 copies of 257 definitions with syntax binders | 0.13 → 0.13 | 0.10 → 0.10 | 22,626,304 → 21,774,336 |
| Cubical algebra with six expanded lambdas | 0.26 → 0.26 | 0.24 → 0.24 | 51,920,896 → 52,084,736 |

For the first input use `--safe` and repeat the same path thirty times.
Import `Agda.Builtin.Nat`, declare `use : (Nat → Nat) → Nat`,
`use f = f zero`, and `syntax use (λ x → b) = apply[ x ] b`.
Repeat `t0 : Nat` and `t0 = apply[ x ] suc x` through `t255`.
Agda double-checked this input.

For the second input copy `Cubical/Data/Nat/Algebra.agda` and its
`cubical.agda-lib` with relative paths intact. Include the pinned
Cubical root. Replace all six `≡[ i ]⟨ B ⟩` with `≡⟨ (λ i → B) ⟩`
in the measurement copy so both builds can finish. Each reported 162
definitions. Median time stayed the same and peak RSS rose by 0.32%
on this input.
