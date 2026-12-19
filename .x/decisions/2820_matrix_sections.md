# 2820. Check unambiguous trailing constructor sections immediately

The recursive step `cong (0g ∷_) (lem0 n)` in Matrix failed at
161:26 because its delayed section was checked against an incompatible
result. With one constructor candidate, the constructor type can supply
the section domain before the congruence proof. Keep the old delay
for overloaded names and leading sections.

The local vector example checks an indexed constructor and a wrong
head against Agda 2.8.0. The original Matrix file exercises the
scheduling failure. See the
[control](../bench/history/2026_12_20_matrix_sections/README.md).
