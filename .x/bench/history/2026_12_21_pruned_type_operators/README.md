# Recover projected bounds under a pruned type operator

With the change isolated on `49056df03`, Agda Unimath's
multiplication-real-numbers passes line 570 and stops at an unsolved
implicit argument at line 738, column 11. This does not establish a
new inventory entry. The isolated run passed 779 native cases in
rename, unification, expression and metavariable tests. The inferred
section and its wrong bound and missing proof cases agree with
Agda 2.8.0 with double checking.

In [two ABBA sequences](controls.tsv), the release at `49056df03`
(A) and the same release with the inverse change (B) checked the
20 definitions of foundation/automorphisms. Mean user time was
1.2525 and 1.205 s respectively. The largest RSS measurements were
156,942,336 and 156,663,808 bytes.
