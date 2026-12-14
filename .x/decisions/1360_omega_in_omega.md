# 1360. Compare infinite sorts with omega-in-omega

Agda 2.8.0 keeps the successor of `Setω` as `Setω₁`.
`--omega-in-omega` makes their indices equivalent during conversion.
Match Agda's `equalSort` and `leqSort` by using this option in the infinite
sort branches. Equality still distinguishes `Setω`, `SSetω` and `Propω`,
and the finite universe comparisons remain strict.
[Agda's command-line options](https://agda.readthedocs.io/en/v2.8.0/tools/command-line-options.html#cmdoption-omega-in-omega)

Load the option with each module's conversion settings and restore the
caller's settings after checking an import. Keep Agda's rejection of the
option under `--safe`. The tests cover indexed infinite sorts with
cumulativity, conversion between different sort kinds, and an import
whose option differs from the importing module's.

Both owned cases and upstream `OmegaInOmega.agda` agree with pinned
Agda 2.8.0. The [benchmark history](../bench/history/2026_12_14_omega_in_omega/README.md)
compares the default checker before and after this change.
