# Suspension and loop space adjunction

[Termination and field boundaries](../../../decisions/1041_loop_adjunction.md)
add HITs.Susp.LoopAdjunction (40 definitions) to the
[previous 481](../2026_12_13_nested_pushout/README.md). Check the
file under Cubical f92da774 with `agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`.
All four modes printed identical output. Agda 2.8.0 checked the
[482 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked215 and SHA-256
`814ee73bf99d00ce17ce956d9f8f8fc20ed93baad6aa6f4adc0439d3c54adbf5`.

Across 29 reduced examples the four modes agreed with Agda 2.8.0
using double checking on 14 successes and 15 rejections. Five
previously rejected examples now pass.

## Mutation checks

In the termination branch selector, replace the source of every field
of a blocked argument by None. In the projected field comparison,
run the branch check only for constructors with zero fields. Rebuild
the two test executables. Each change fails its new case with exit 2.

| Suite | Incorrectly accepted by the mutation |
| --- | --- |
| termination | A nested call on the original natural under a field swap |
| copatterns | A line returning the right payload at the left endpoint |

Restoring the implementations passed all 51 termination and 46
copattern cases and their two differential checks.

## Equal-output control

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on HITs.FiniteMultiset.Properties and Data.Fin.Recursive.Properties.
Both builds printed 52 and 81 definitions with identical output.
Against abf86b06 across [eight pairs](pairs.csv), median wall time
moved from 980 to 975 ms and median user time stayed at 940 ms.
Median peak RSS moved from 98,492,416 to 98,525,184 bytes and median
instructions rose 0.02%. Other checks ran concurrently.
