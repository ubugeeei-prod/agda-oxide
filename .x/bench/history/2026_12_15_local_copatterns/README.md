# Local field clauses in Prelude

All seven [new roots](additions.txt) failed before decision
[1908](../../../decisions/1908_local_copatterns.md). Agda 2.8.0 checked each
original from agda_prelude at 4230566d with --no-libraries --ignore-interfaces
--double-check -i src. Ag2O check --jobs 1 --diagnostics compact with that
source directory as its include root reported 25, 33, 31, 35, 37, 45 and 15
definitions in file order in reference, cached, projection and native modes.

## Known carrier control

Repeat the local bundle in the regression 140 times with distinct bundle and
equality names. Give the earlier operation the closed type Op Nat and one
clause computing suc x. Check its value at zero by refl before the later
bundle declaration and at three through the bundle by refl afterwards.
Both OxCaml 5.4.0+ox builds checked all 986 definitions with identical output.

[Eight alternating process pairs](samples.csv) compare the prior checker
(solved) and this change (fpost) on macOS with /usr/bin/time -lp, check
--jobs 1 --diagnostics compact. Wall time was 0.01 s throughout. Mean user
time was 0.00625 s in both builds at 0.01 s resolution. Mean peak RSS rose
by 43,008 bytes (0.20%) and retired instructions rose by 0.17%. This control
cannot establish a speedup.
