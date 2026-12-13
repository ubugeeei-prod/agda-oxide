# Weak equivalences and functor composition

The [combined inventory](checked.txt) adds three original modules
to the [previous 782](../2026_12_14_nested_squares/checked.txt).
This brings Cubical f92da774 to 785 of 1,257 files (62.45%).
The first unresolved argument in WeakEquivalence occurred at line 63.
[Decision 1201](../../../decisions/1201_packed_pair.md) covers that
equation and the two subsequent conversion failures.

| Module under Cubical.Categories | Definitions |
| --- | ---: |
| Equivalence.WeakEquivalence | 38 |
| Functor.ComposeProperty | 138 |
| RezkCompletion.Base | 4 |

Run `ag2o check --jobs 1 --diagnostics compact --include ROOT FILE`
on each original module. The integrated CLI SHA-256 was
`1794b7ae7fc5dbd13a57dda640019c9ebb9389ca09730054652278bdac25f5ff`.
The default budget still stops RezkCompletion.Construction and
the RezkCompletion public importer. Neither is counted.

See the [paired measurements and Agda controls](../2026_12_14_packed_pair/README.md)
for the upstream check and its separate double-check limitation.
